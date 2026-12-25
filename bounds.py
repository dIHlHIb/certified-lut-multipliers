"""Exact reachability for three sites and matching for one level."""
from itertools import combinations
from collections import Counter
from check import specs, columns


def constant_on(f, groups):
    return all((f & g) in (0, g) for g in groups)


def edges(available, outputs, todo, free_inversions):
    """Unordered output pairs that can occupy the next physical LUT."""
    fits = set()
    full = (1 << available[0].bit_length()) - 1  # x0 is high in the last row
    for common in combinations(available, 5):
        groups = [full]
        for bit in common:
            groups = [part for g in groups for part in (g & bit, g & ~bit) if part]
        # O5 must be single-valued within every common-address class.
        lower = [i for i in todo if constant_on(outputs[i], groups)]
        if not lower:
            continue
        # Tying the selector high allows arbitrary independent tables.
        fits.update(frozenset(pair) for pair in combinations(lower, 2))
        for s in set(available).difference(common):
            # Other selector values (constant or repeated pin) give no new pair.
            for high in ([s, s ^ full] if free_inversions else [s]):
                low = full ^ high
                possible = {j for j in todo if j not in lower and
                            constant_on(outputs[j], [g & high for g in groups])}
                for i in lower:
                    for j in possible:
                        diff = (outputs[i] ^ outputs[j]) & low
                        if diff == 0 or (free_inversions and diff == low):
                            fits.add(frozenset((i, j)))
    return fits


def three_sites(inputs, outputs):
    all_bits = frozenset(range(6))
    frontier = {frozenset()}
    sizes = []
    for _ in range(3):
        after = set()
        for done in frontier:
            wires = inputs + [outputs[i] for i in done]
            for pair in edges(wires, outputs, all_bits - done, True):
                after.add(done | pair)
        frontier = after
        sizes.append(len(frontier))
    return sizes


def one_layer(inputs, outputs):
    rows = 1 << len(inputs)
    support = [sum(any(((f >> r) ^ (f >> (r ^ (1 << i)))) & 1
                       for r in range(rows)) for i in range(len(inputs))) for f in outputs]
    if max(support) > 6:
        assert support[4:] == [7, 7]
        return None
    choices = edges(inputs, outputs, range(6), False)
    return 6 - max(n for n in range(4) for selected in combinations(choices, n)
                   if len(set().union(*selected)) == 2*n)


def forced_chain(x, p):
    # No spare pin for a helper, so the only possible layers are made of pairs.
    bits = frozenset(range(6))
    first = edges(x, p, bits, True)
    assert first == {frozenset(t) for t in [(0, 1), (0, 2), (1, 2)]}
    for start in first:
        next_pairs = edges(x + [p[i] for i in start], p, bits - start, True)
        assert next_pairs == ({frozenset((2, 3))} if start == {0, 1} else set())
    print("15624 needs a chain of three sites at cost three")


if __name__ == "__main__":
    distribution = Counter()
    for name, (a, b, w, spec, count, _) in specs():
        if w != 6 or name.startswith("direct"):
            continue
        x, p = columns(a, b, w, spec)
        # columns() checked the six nontrivial, distinct demands.
        assert len(set(p)) == 6 and set(p).isdisjoint(x)
        direct = one_layer(x, p)
        if name.startswith("tile"):
            assert count == 3
            assert direct == (None if name in {"tile_15576", "tile_15610", "tile_15624"} else 4)
            if name == "tile_15624":
                forced_chain(x, p)
            distribution[direct] += 1
        else:
            states = three_sites(x, p)
            assert states[-1] == 0 and count == 4
            assert direct == (4 if name == "mul42_su" else 5)
            print(name, "reachable sets after 1,2,3 sites:", states, "one level:", direct)
    assert distribution == {4: 26, None: 3}
    print("29 tile lower bounds = 3. One-level minima (None = impossible):", dict(distribution))
