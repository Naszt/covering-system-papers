"""Replace two ternary cylinders in the 13-row and reuse 29,31 in the tail."""
from fractions import Fraction as F
from unittest.mock import patch

import verify_density_six_mixed as mix
from verify_density_six_alternating import transfer, target
from verify_density_six_grid import grid
from verify_density_six_levels import CORE, U, Y, B, mass, check, fixed_inputs, check_depths
from verify_density_six_weighted_arrows import Axis, ROOT, attach, arrow, cost

PAIR = {
    31: {53: (67, 61, 59), 47: (67, 61, 59), 43: (67, 61, 59),
         41: (67, 61, 59), 37: (61, 59), 29: ()},
    29: {47: (67, 61, 59, 53), 43: (67, 61, 59, 53),
         41: (61, 59, 53), 37: (61, 59, 53)},
}
SMALL = (13, 17, 19, 23, 29, 31)


def thirteen():
    prime = Axis((0, 0), 0)
    binary = [[{2: a}] for a in (B, prime, Axis((0,)), ROOT)]
    six = [attach(f, 5, Y) for f in binary] + [arrow(binary, 5, Y.word), binary[0]]
    seven = [attach(f, 7, U[7]) for f in six] + [arrow(six, 7, U[7].word)]
    extra = attach(binary[1], 7, U[7])
    pairs = [(0, 1), (2, 3), (5, 7), (4, 6)]
    eight = seven + [extra]
    batch = seven + [arrow([eight[i], eight[j]], 3) for i, j in pairs]
    t = U | {11: Axis((9,))}
    inputs = [attach(f, 11, t[11]) for f in batch]
    ten = fixed_inputs(U, CORE, 10, F(95, 4))
    inputs.append(arrow(ten, 11, t[11].word))
    assert len(inputs) == 12
    check_depths([row for f in inputs for row in f], mix.CORE)
    assert sum(check(f, t, mix.CORE) for f in inputs) == F(249, 8)
    full = arrow(inputs, 13)
    assert check(full, t, mix.CORE+(13,)) == F(83, 32)
    # For the ninth exit (zero-based), peel off the first 13 and 3 digits.
    cuts = []
    assert len(inputs[9]) == 2
    for i, f in enumerate(inputs[9]):
        assert f[3] == Axis((), i) and f[2] == (B, prime)[i]
        assert 5 not in f
        cut = t | {13: Axis((9,)), 3: Axis((i,))}
        deleted = [f | {13: cut[13], 3: cut[3]}]
        assert check(deleted, cut, mix.CORE+(13,)) == 5
        assert mass(cut) == F(1, 60060)
        cuts.append(cut)
    return cuts


def small_support(labels, p):
    # Preserve exactly the supports of possible collisions with the new tail.
    if p > 31:
        return frozenset()
    if p < 11:
        return labels
    return frozenset(label | {p} for label in labels)


def head(cuts):
    values, pool = {}, set()
    for z in (0, 1):
        node = mix.builder({2: 2, 3: z, 5: 1, 7: 1, 11: 1})
        for i, q in enumerate(mix.PRIORITY):
            if q == 13 or (q == 23) != z:
                continue
            helpers = tuple(sorted(mix.PRIORITY[i+1:] + mix.EXTRA))
            rate, count, labels = node(q, helpers, mix.PLANS[q])
            assert all(next(p for p in mix.PRIORITY if p in s) == q for s in labels)
            values[q] = rate
            pool.update(s for s in labels if 11 not in s)
            print("head", q, rate, count, flush=True)
    initial = (grid() + (values[23]-4)/3 + values[19] + values[17]
               + F(83, 32) + F(95, 40))/11
    assert initial == F(448288070308124319903320516727371, 230736493631906405866505502720000)
    saving = F(0)
    for i, (q, plan) in enumerate(PAIR.items()):
        axes = mix.CORE + (13,)
        depths = {p: len(cuts[i][p].word) for p in axes}
        node = mix.builder(depths, axes)
        helpers = tuple(p for p in mix.EXTRA if p not in tuple(PAIR)[:i+1])
        rate, count, labels = node(q, helpers, plan)
        assert all(next(p for p in PAIR if p in s) == q for s in labels)
        assert all(not s.intersection({17, 19, 23}) for s in labels)
        pool.update(s for s in labels if 11 not in s)
        saving += (5-rate)*mass(cuts[i])
        print("pair", q, rate, count, float(rate), flush=True)
    return initial, saving, pool


def tails(pool):
    transfer()
    saving, used = F(), set()
    for q, d, n, helpers, plan, shift in (
        (13, 2, 0, (17, 19, 23, 29), {19: (23,), 17: (23,)}, True),
        (17, 3, 0, (19, 23), {23: (), 19: ()}, False),
        (19, 2, 1, (23, 29, 31), {29: (31,), 23: (31,)}, True),
    ):
        t = target(d, n)
        depth = {p: len(a.word) for p, a in t.items()}
        if shift:
            assert depth.pop(7) == 2
        assert set(helpers) <= set(SMALL)
        price, count, labels = mix.builder(depth, CORE)(q, helpers, plan)
        assert all(min(s) == q for s in labels)
        assert not used.intersection(labels)
        used.update(labels)
        matches = [s for s in pool if s - {"7=1"} in labels]
        assert all(shift and "7=1" in s for s in matches)
        print("tail", q, price, count, len(matches), flush=True)
        saving += (4-price)*mass(t)
    return saving


def main():
    cuts = thirteen()
    with patch.object(mix, "mark", small_support):
        prior, gain, pool = head(cuts)
        tail = tails(pool)
    old = F(33305132700587218287720669964407371, 32303109108466896821310770380800000)
    total = F(83, 80) - (F(11, 4)-prior)/140 - gain - tail
    assert total == F(111846579627264367165402724542552074050639, 108483776442557026196754427763333529600000)
    assert total < F(1030999, 1000000) < F(1031, 1000) < old
    print("new gain", old-total, float(old-total))
    print("bound", total, float(total))
    return None,total


if __name__ == "__main__":
    start_cost, end_cost = main()
