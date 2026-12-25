"""Controlled comparison with arithmetic RTL mapped in separate Yosys and ABC steps."""
import sys
from pathlib import Path
from check import specs, columns
from collections import Counter
from functools import lru_cache
from itertools import product, combinations


def prepare():
    rtl = []
    ys = ["read_verilog ref.v", "synth -noabc", "design -save gates"]
    abc = ["read_lut lut6.lib"]
    for name, (a, b, w, spec, *_) in specs():
        if name.startswith("direct"):
            continue
        if isinstance(spec, tuple):
            expression = " + ".join(f"(y[{j}] ? ((6'd{m} & x) << {j}) : 6'd0)"
                                    for j, m in enumerate(spec))
        elif spec == "uu":
            expression = "x * y"
        else:
            # Sign or zero extend both operands explicitly before multiplication.
            def extend(k, n, s):
                bit = f"{k}[{n-1}]" if s == "s" else "1'b0"
                return "{{" + str(w-n) + "{" + bit + "}}, " + k + "}"
            expression = extend("x", a, spec[0]) + " * " + extend("y", b, spec[1])
        rtl.append(f"module {name}(input [{a-1}:0] x, input [{b-1}:0] y, output [{w-1}:0] p);\n"
                   f"assign p = {expression};\nendmodule\n")
        ys += ["design -load gates", f"hierarchy -top {name}", f"write_blif -noalias {name}.blif"]
        abc += [f"read_blif {name}.blif", "strash", "&get -n", "&fraig -x", "&put",
                "scorr", "dc2", "dretime", "strash", "dch -f", "if", "mfs2",
                "lutpack -S 1", f"write_blif {name}.out.blif"]
    Path("lut6.lib").write_text("".join(f"{i} 1.0 1.0\n" for i in range(1, 7)))
    Path("ref.v").write_text("\n".join(rtl))
    Path("map.ys").write_text("\n".join(ys)+"\n")
    for tag, mode in MODES.items():
        commands = [mode if cmd == "if" else cmd.replace(".out.blif", f".{tag}.out.blif")
                    for cmd in abc]
        Path(tag+".abc").write_text("\n".join(commands)+"\n")


MODES = {"map6": "if", "area6": "if -a", "map5": "if -K 5", "area5": "if -K 5 -a"}


def read_map(name, a, b, w, spec, tag):
    text = Path(f"{name}.{tag}.out.blif").read_text().replace("\\\n", " ")
    header, *blocks = text.strip().removesuffix(".end").split(".names ")
    assert ".model "+name in header
    primary, goal = columns(a, b, w, spec)
    pins = [f"{port}[{i}]" for port, width in (("x", a), ("y", b)) for i in range(width)]
    assert set(header.split(".inputs")[1].split(".outputs")[0].split()) == set(pins)
    assert set(header.split(".outputs")[1].split()) == {f"p[{i}]" for i in range(w)}
    signals = dict(zip(pins, primary))
    lut = {}
    for block in blocks:
        head, *lines = block.strip().splitlines()
        *args, out = head.split()
        assert 2 <= len(args) <= 6 and len(set(args)) == len(args)
        assert out not in signals and out not in lut
        cover = {}
        for line in lines:
            cube, value = line.split()
            assert value in ("0", "1") and len(cube) == len(args)
            for bits in product(*[{"0": [0], "1": [1], "-": [0, 1]}[k] for k in cube]):
                assert cover.setdefault(bits, int(value)) == int(value)
        assert len(set(cover.values())) == 1
        table = {bits: cover.get(bits, 1-int(value)) for bits in product((0, 1), repeat=len(args))}
        # Remove locally unused pins, without using global don't cares.
        keep = [j for j in range(len(args)) if
                any(table[t] != table[t[:j]+(1-t[j],)+t[j+1:]] for t in table)]
        lut[out] = ([args[i] for i in keep],
                    {tuple(t[i] for i in keep): v for t, v in table.items()})
    pending = set(lut)
    while pending:
        ready = [o for o in pending if set(lut[o][0]) <= signals.keys()]
        assert ready
        for o in ready:
            args, table = lut[o]
            signals[o] = sum(table[tuple(signals[i] >> r & 1 for i in args)] << r
                             for r in range(1 << (a+b)))
            pending.remove(o)
    assert [signals[f"p[{i}]"] for i in range(w)] == goal
    live = {f"p[{i}]" for i in range(w)}
    for _ in range(len(lut)):
        live.update({s for t in live for s in lut[t][0] if s in lut})
    return {k: lut[k] for k in lut if k in live}


def compatible(f, g):
    union = set(f[0]) | set(g[0])
    if len(union) <= 5:
        return True
    if len(union) == 6:
        for (a, lower), (b, both) in [(f, g), (g, f)]:
            for s in union.difference(a):
                # Try I5=s with the same five wires for both, ordinary polarity.
                if all(lower[tuple(row[i] for i in a)] == both[tuple(row[i] for i in b)]
                       for row in (dict(zip(union, bits)) for bits in product((0, 1), repeat=6))
                       if not row[s]):
                    return True
    return False


def pack(lut):
    # Minimize occupied sites by scheduling one or two ready nodes per step.
    keys = tuple(lut)
    needs = [sum(1 << keys.index(p) for p in lut[k][0] if p in lut) for k in keys]
    pairs = {(i, j) for i, j in combinations(range(len(keys)), 2)
             if compatible(lut[keys[i]], lut[keys[j]])}

    @lru_cache(None)
    def visit(left):
        if not left:
            return 0
        ready = [i for i, deps in enumerate(needs) if left >> i & 1 and not deps & left]
        choices = [1 << i for i in ready]
        choices.extend((1 << i) | (1 << j) for i, j in combinations(ready, 2) if (i, j) in pairs)
        return 1 + min(visit(left ^ s) for s in choices)
    return visit((1 << len(keys))-1)


def compare():
    total, ties = Counter(), []
    print("ABC single-output nodes / packed sites")
    print("module         " + "".join(f"{k:>9}" for k in MODES) + "     here")
    for name, (a, b, w, spec, goal, _) in specs():
        if name.startswith("direct"):
            continue
        scores = []
        for tag in MODES:
            lut = read_map(name, a, b, w, spec, tag)
            scores.append((len(lut), pack(lut)))
        best = min(s for _, s in scores)
        if name.startswith("tile"):
            total[best] += 1
            if best == goal:
                ties.append(name)
        print(f"{name:15}" + "".join(f"{n:6}/{s:2}" for n, s in scores) + f"{goal:9}")
    print("Best packed tile distribution", dict(sorted(total.items())))
    print("Ties", *ties)


if __name__ == "__main__":
    if sys.argv[1:] == ["prepare"]:
        prepare()
    elif sys.argv[1:] == ["compare"]:
        compare()
    else:
        raise SystemExit("expected prepare or compare")
