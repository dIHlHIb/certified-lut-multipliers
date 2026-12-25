"""Replay each mapped bit once per input row, using the Yosys JSON wiring."""
import json
import re
import sys
from collections import Counter
from pathlib import Path
from check import specs, columns


def replay(module, params, counts):
    a, b, w, spec, sites, depth = params
    _, expected = columns(a, b, w, spec)
    ports = module["ports"]
    assert set(ports) == set("xyp")
    for key, n in zip("xyp", (a, b, w)):
        assert len(ports[key]["bits"]) == n
        assert ports[key]["direction"] == ("output" if key == "p" else "input")
    primary = ports["x"]["bits"] + ports["y"]["bits"]
    assert len(set(primary)) == a+b and all(type(k) is int for k in primary)
    levels = {k: 0 for k in primary + ["0", "1"]}
    pending = list(module["cells"].values())
    assert len(pending) == sites
    actions = []
    while pending:
        for site in pending:
            kind = site["type"]
            assert re.fullmatch("LUT([1-6]|6_2)", kind)
            n = int(kind[3])
            pins = site["connections"]
            outputs = ["O5", "O6"] if kind == "LUT6_2" else ["O"]
            assert set(pins) == set(outputs + [f"I{i}" for i in range(n)])
            assert all(len(v) == 1 for v in pins.values())
            args = [pins[f"I{i}"][0] for i in range(n)]
            if all(k in levels for k in args):
                break
        else:
            raise AssertionError("missing driver or cycle")
        pending.remove(site)
        counts[kind] += 1
        if kind == "LUT6_2":
            assert args[5] == "1"
        init = site["parameters"]["INIT"]
        assert len(init) == 2**n and set(init) <= {"0", "1"}
        for out in outputs:
            k, = pins[out]
            assert type(k) is int and k not in levels
            ins = args[:5] if out == "O5" else args
            actions.append((k, ins, int(init, 2)))
            levels[k] = 1 + max(levels[v] for v in ins)

    target = ports["p"]["bits"]
    assert max(levels[k] for k in target) == depth
    for r in range(2**(a+b)):
        nets = {"0": 0, "1": 1}
        nets.update({k: r >> i & 1 for i, k in enumerate(primary)})
        for k, ins, init in actions:
            address = sum(nets[v] << i for i, v in enumerate(ins))
            nets[k] = init >> address & 1
        assert [nets[k] for k in target] == [v >> r & 1 for v in expected], r


if __name__ == "__main__":
    modules = json.loads(Path(sys.argv[1]).read_bytes())["modules"]
    counts = Counter()
    for name, params in specs():
        replay(modules[name], params, counts)
    print("Mapped netlists passed row-by-row replay", dict(counts))
