"""Four price-seven cuts in the 17 and 19 rows, using 37, 41, 43."""
from fractions import Fraction as F

import verify_density_six_mixed as mix
from verify_density_six_levels import B, Y, U, check, check_depths, fixed_inputs, mass
from verify_density_six_weighted_arrows import Axis, ROOT, arrow, attach

OLD19 = F(104196444150957296447729706661, 33348243045513283114106880000)
PREVIOUS = F(1901370222220752065445472534531092244828319,
             1844224199523469445344825271976670003200000)
P37 = {61: (67, 59), 59: (67,), 53: (67,), 47: (67,), 43: (67,), 41: (67,)}
P41 = {p: s for p, s in P37.items() if p != 41}
P43 = {67: (), 61: (), 59: (), 53: (), 47: ()}


def block_value(inputs, target, axes, k, value):
    assert len(inputs) == k
    leaves = [leaf for f in inputs for leaf in f]
    check_depths(leaves, axes)
    assert all(leaf[11].depths()[0] >= 1 for leaf in leaves)
    assert sum(check(f, target, axes) for f in inputs) == value
    print("inputs", target[11].word, k, value, len(leaves), flush=True)
    return value


def assemble(i):
    t = U | {11: Axis((i,))}
    base = mix.CORE
    a = Axis((0, 0), 0)
    binary = [[{2: x}] for x in (B, a, Axis((0,)), ROOT)]
    w = [attach(f, 5, Y) for f in binary] + [arrow(binary, 5, Y.word)] + binary[:2]
    nine = [attach(f, 7, U[7]) for f in w]
    nine += [attach(binary[0], 5, Y), arrow(w[:6], 7, U[7].word)]
    ten = nine + [attach(binary[1], 5, Y)]
    j = [attach(f, 11, t[11]) for f in nine] + [arrow(ten, 11, t[11].word)]
    block_value(j, t, base, 10, F(663, 20))
    paired = [arrow(j[r:r+2], 3) for r in range(0, 10, 2)]
    assert paired[3][-1] == {2: B, 3: Axis((), 1), 5: Y, 11: t[11]}
    twelve = fixed_inputs(t, base, 12, F(249, 8))
    assert all(f[11].depths()[0] >= 1 for g in twelve for f in g)
    sixteen = j + paired + [arrow(twelve, 13)]
    block_value(sixteen, t, base+(13,), 16, F(8371, 160))
    if i == 8:
        return [sixteen[13][-1] | {17: Axis((16, 13))}]

    # The fourteen inputs are direct. Each of the following two batches
    # has just one additional arrow with positive 17-exponent.
    v = [attach(f, 7, U[7]) for f in w[:6]] + [arrow(w[:6], 7, U[7].word),
                                             attach(binary[1], 7, U[7])]
    pairs = [(0, 1), (2, 3), (5, 7), (4, 6)]
    batch = v[:7] + [arrow([v[a], v[b]], 3) for a, b in pairs]
    first = [attach(f, 11, t[11]) for f in batch]
    first.append(arrow(fixed_inputs(U, (2, 3, 5, 7), 10, F(95, 4)), 11, t[11].word))
    fourteen = first + [attach(v[7], 11, t[11]), arrow(first, 13)]
    block_value(fourteen, t, base+(13,), 14, F(1239, 32))
    fifteen = fourteen + [arrow(sixteen, 17)]
    eighteen = sixteen + [attach(ten[9], 11, t[11]), arrow(sixteen, 17)]
    block_value(fifteen, t, base+(13, 17), 15, F(107491, 2560))
    block_value(eighteen, t, base+(13, 17), 18, F(160227, 2560))
    return [sixteen[13][-1] | {19: Axis((14,)), 17: Axis((13,))},
            eighteen[13][-1] | {19: Axis((18, 13))},
            sixteen[13][-1] | {19: Axis((18, 17)), 17: Axis((13,))}]


def confirm_old_row():
    node = mix.builder({2: 2, 3: 0, 5: 1, 7: 1, 11: 1})
    h = (13, 17, 23) + mix.EXTRA
    available = set(h)
    old, size, _ = node(19, h, mix.PLANS[19])
    assert old == OLD19 and size == 3913267
    assert tuple(mix.PLANS[19]) == (31, 29, 23)
    subtotal = F()
    for p, sub in mix.PLANS[19].items():
        available.remove(p)
        hs = tuple(sorted(available | {19}))
        value, count, _ = node(p, hs, dict.fromkeys(sub, ()))
        print("unchanged", p, value, count, flush=True)
        subtotal += value
    assert (F(107491, 2560)+F(160227, 2560)/18+subtotal)/19 == OLD19


def main():
    removed = assemble(8) + assemble(7)
    rows = [(17, 37, (13,) + mix.EXTRA[3:], P37, 289),
            (19, 37, (13,) + mix.EXTRA[3:], P37, 323),
            (19, 41, (13, 17) + mix.EXTRA[4:], P41, 361),
            (19, 43, (13,) + mix.EXTRA[5:], P43, 6137)]
    assert len(removed) == len(rows)
    savings = F()
    prior = {17: set(), 19: set()}
    for leaf, (q, p, helpers, plan, divisor) in zip(removed, rows):
        assert leaf[3] == Axis((), 1) and 7 not in leaf
        t = leaf | {3: Axis((1,)), 7: U[7]}
        fixed = leaf | {3: t[3]}
        assert check([fixed], t, tuple(sorted(t))) == 7
        assert mass(t) == F(1, 4620*divisor)
        depths = {a: len(x.word) for a, x in t.items()}
        # Reserve one copy of the outer q, even if it is repeated.
        depths[q] -= 1
        axes = tuple(sorted(depths))
        assert all(r not in axes+helpers for r in (23, 29, 31))
        if q == 17:
            assert 19 not in axes+helpers
        assert prior[q].isdisjoint(axes + helpers + (p,))
        prior[q].add(p)
        node = mix.builder(depths, axes)
        rate, size, _ = node(p, helpers, plan)
        assert rate < 7
        savings += (7-rate)*mass(t)
        print("patch", t, rate, float(rate), size, flush=True)
    total = PREVIOUS - savings
    assert total == F(6630877607281746453594723020947095128215005988649,
                      6431604644368332571248349343074870245929779200000)
    assert total < F(1030984, 1000000)
    confirm_old_row()
    print("saving", savings, float(savings))
    print("bound", total, float(total))
    return PREVIOUS,total


if __name__ == "__main__":
    start_cost, end_cost = main()
