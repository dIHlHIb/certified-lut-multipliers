"""Exhaustive source-level check. Accept only the Verilog subset used here."""
import csv
import hashlib
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O")


def masks():
    with (ROOT / "tiles.tsv").open() as f:
        header, *data = csv.reader(f, delimiter="\t")
    assert header == ["line", "rows", "transpose_line", "cost"]
    assert len(data) == len({r[0] for r in data}) == len({r[1] for r in data}) == 29
    assert Counter(r[1].count("1") for r in data) == {7: 27, 8: 2}
    for line, rows, other, cost in data:
        assert re.fullmatch(r"[01]{4}(/[01]{4}){2}", rows) and cost == "4"
        yield int(line), tuple(int(s[::-1], 2) for s in rows.split("/")), int(other)


def comparison(path):
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "576fa560797ce8480a7e4bff8035563a68f11b8ddd12aad6c18682641e734956")
    lines = raw.decode().splitlines()
    assert lines[:2] == ["BACKEND: virtex", "RESULTS:"]
    table = {}
    for i, line in enumerate(lines[2:lines.index("SUMMARY:")], 3):
        key, stats = line.strip().split(": ")
        assert key not in table
        table[key] = (i, dict(t.split("=") for t in stats.split(", ")))
    for line, m, other in masks():
        grid = [f"{v:04b}"[::-1] for v in m]
        maximum = sum(v << j for j, v in enumerate(m))
        assert maximum.bit_length() == 6
        for row, mat in [(line, grid), (other, zip(*grid))]:
            key = "-".join("_".join(s) for s in mat)
            n, stats = table[key]
            assert n == row and stats["costs"] == "4"
            assert stats["slack"] == f"{(63-maximum)/64:.3f}"
    for key, row in [("1_1_1-1_1_1-1_1_1", 23053),
                     ("1_1_1_1-1_1_1_1", 17159), ("1_1-1_1-1_1-1_1", 17146)]:
        assert table[key][0] == row and table[key][1]["costs"] == "4"
    print("Verified pinned Virtex summary, 58 mask entries and three full entries")


def word(v, width, mode):
    return v - (1 << width) if mode == "s" and v >> (width-1) else v


def columns(a, b, w, spec):
    # Row x + 2**a * y. Keep each column as an integer bit vector.
    outcomes = []
    for y in range(1 << b):
        for x in range(1 << a):
            if isinstance(spec, tuple):
                z = sum((x & mask) << j for j, mask in enumerate(spec) if y >> j & 1)
                assert z < 1 << w
            else:
                z = word(x, a, spec[0]) * word(y, b, spec[1])
                assert w == a+b
            outcomes.append(z)
    n = len(outcomes)
    def transpose(values, width):
        return [sum(((z >> i) & 1) << r for r, z in enumerate(values)) for i in range(width)]
    primary, product = transpose(range(n), a+b), transpose(outcomes, w)
    # All vanish at row zero. Thus distinct also means distinct up to complement.
    assert all(v & 1 == 0 for v in primary + product)
    assert len(set([0] + primary + product)) == 1+a+b+w
    return primary, product


def specs():
    for line, m, _ in masks():
        yield f"tile_{line}", (4, 3, 6, m, 3, 3 if line == 15624 else 2)
    for a, b in [(3, 3), (4, 2)]:
        for sign in ("uu", "su", "us", "ss"):
            key = f"{a}{b}_{sign}"
            yield "mul"+key, (a, b, 6, sign, 4, 2)
            yield "direct"+key, (a, b, 6, sign, 4 if key == "42_su" else 5, 1)
    for a in (4, 5, 6):
        yield f"mul{a}3_uu", (a, 3, a+3, "uu", 4+3*(a-3), 2+2*(a-3))
    yield "mul44_ss", (4, 4, 8, "ss", 11, 6)


def modules(source):
    src = re.sub(r"//[^\n]*", "", source)
    *parts, tail = src.split("endmodule")
    assert not tail.strip()
    for part in parts:
        decl, *body, empty = map(str.strip, part.split(";"))
        assert not empty
        name, x, y, p = re.fullmatch(
            r"module (\w+)\(input \[(\d+):0\] x, input \[(\d+):0\] y, output \[(\d+):0\] p\)", decl
        ).groups()
        yield name, tuple(int(i)+1 for i in (x, y, p)), body


def evaluate(body, a, b, w, spec, sites, depth):
    primary, target = columns(a, b, w, spec)
    full = (1 << (1 << (a+b))) - 1
    values = {"1'b0": (0, 0), "1'b1": (full, 0)}
    names = {}
    instances = set()

    def declare(name, width):
        assert name not in names and name not in instances
        names[name] = [f"{name}[{i}]" for i in range(width)] if width else [name]

    def expand(token):
        if token in ("1'b0", "1'b1"):
            return [token]
        base, hi, lo = re.fullmatch(r"(\w+)(?:\[(\d+)(?::(\d+))?\])?", token).groups()
        if hi is None:
            return names[base]
        assert names[base][0] != base
        assert 0 <= int(lo or hi) <= int(hi) < len(names[base])
        return names[base][int(lo or hi):int(hi)+1]

    def scalar(token):
        one, = expand(token)
        return one

    def drive(dst, value):
        assert dst not in values, dst
        values[dst] = value

    for k, width in zip("xyp", (a, b, w)):
        declare(k, width)
    for wire, signal in zip(names["x"]+names["y"], primary, strict=True):
        drive(wire, (signal, 0))

    dual = 0
    for statement in body:
        if statement.startswith("wire "):
            high, label = re.fullmatch(r"wire (?:\[(\d+):0\] )?(\w+)", statement).groups()
            declare(label, int(high)+1 if high else None)
        elif statement.startswith("assign "):
            dst, src = statement[7:].split(" = ")
            for t, s in zip(expand(dst), expand(src), strict=True):
                drive(t, values[s])
        else:
            kind, init, label, connections = re.fullmatch(
                r"(LUT6(?:_2)?) #\(\.INIT\(64'h([\dA-Fa-f]{16})\)\) (\w+) \((.*)\)",
                statement, re.S).groups()
            assert label not in names and label not in instances
            instances.add(label)
            ports = {}
            for item in connections.split(","):
                pin, token = re.fullmatch(r"\.(\w+)\(([^()]+)\)", item.strip()).groups()
                assert pin not in ports
                ports[pin] = scalar(token)
            inputs = [ports.pop(f"I{i}") for i in range(6)]
            is_pair = kind == "LUT6_2"
            assert sorted(ports) == (["O5", "O6"] if is_pair else ["O"])
            if is_pair:
                dual += 1
                assert inputs[5] == "1'b1"  # stronger invariant of these examples
            # Partition rows into INIT addresses by appending high pins in order.
            bins = [full]
            level = 0
            for index, signal in enumerate(inputs):
                bit, d = values[signal]  # all drivers must precede this site
                level = max(level, d+1)
                bins = [r & ~bit for r in bins] + [r & bit for r in bins]
                if index == 4 and is_pair:
                    lo = sum(r for i, r in enumerate(bins) if int(init, 16) >> i & 1)
                    drive(ports["O5"], (lo, level))
            hi = sum(r for i, r in enumerate(bins) if int(init, 16) >> i & 1)
            drive(ports["O6" if is_pair else "O"], (hi, level))
    assert len(instances) == sites
    actual, levels = zip(*(values[wire] for wire in names["p"]))
    for i, (v, t) in enumerate(zip(actual, target, strict=True)):
        diff = v ^ t
        assert not diff, (i, "first failing row", (diff & -diff).bit_length()-1)
    assert max(levels) == depth
    return max(levels), dual


def check(source, verbose=True):
    required = dict(specs())
    assert len(required) == 49
    rows = total = pairs = 0
    depths = Counter()
    for name, widths, body in modules(source):
        param = required.pop(name)
        assert widths == param[:3]
        d, count = evaluate(body, *param)
        rows += 1 << sum(widths[:2])
        total += param[4]
        pairs += count
        if name.startswith("tile"):
            depths[d] += 1
        elif verbose:
            print(f"{name:14} {param[4]:2} sites  depth {d}")
    assert not required, required
    print("29 tiles at 3 sites each, counts by depth", dict(depths))
    print(f"49 circuits, {rows} input rows, {pairs} LUT6_2 and {total-pairs} LUT6")


if __name__ == "__main__":
    source = "\n".join((ROOT / f).read_text() for f in ("products.v", "extra.v"))
    check(source)
    for old, new in [("00006AC00000A0A0", "00006AC00000A0A1"), (".I5(1'b1)", ".I5(1'b0)")]:
        assert old in source
        try:
            check(source.replace(old, new, 1), verbose=False)
        except AssertionError:
            continue
        raise AssertionError("accepted bad netlist")
    print("Rejected INIT and I5 mutations")
    if len(sys.argv) == 2:
        comparison(sys.argv[1])
    else:
        assert len(sys.argv) == 1
