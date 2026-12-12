"""Replace the six inputs at exactly the second 7-adic depth."""
from fractions import Fraction as F
from itertools import combinations

from verify_density_six_levels import BY, CORE, check, mass
from verify_density_six_nested import TAIL, layer
from verify_density_six_weighted_arrows import Axis, arrow, cost, separate_moduli
from verify_density_six_five_patches import B, exit_index


def six_inputs():
    left = [{2: B}]
    right = [{2: Axis((0, 0), 0)}]
    even = [{2: Axis((0,))}]
    paired = arrow([left, right], 3)
    first = [[row | {5: BY[5]} for row in group]
             for group in (left, right, even, paired)]
    fifth = arrow([left, right, even, paired], 5, (0,))
    last = [row | {5: BY[5]} for row in arrow([even, [{}]], 3)]
    families = first + [fifth, last]
    assert sum(check(group, BY, (2, 3, 5)) for group in families) == F(37, 4)
    rows = [row for group in families for row in group]
    assert all(separate_moduli(a, b) for a, b in combinations(rows, 2))
    assert last[1] == {3: Axis((), 1), 5: Axis((0,))}
    return families


def improve(limit, old_bound, old_saving):
    # The previous 7-adic depth two had the original six inputs of total
    # relative cost 9, less the three cuts checked in sections 9 and 10.
    unit = mass(BY) / 49
    assert unit == F(1, 980)
    families = six_inputs()
    direct = []
    for j, group in enumerate(families):
        node = Axis((6, j))
        assert exit_index(7, Axis((), j), node) == 1
        direct.extend(row | {7: node} for row in group)
    base = cost(direct)
    assert base == F(37, 4) * unit
    count_cuts = sum(p <= limit for p in TAIL)
    tail = direct[-1] | {3: Axis((2,) * count_cuts, 1)}
    remaining = cost(direct[:-1] + [tail])

    labels = set()
    cuts = F(0)
    for i, (q, (j, ternary, helpers)) in enumerate(TAIL.items()):
        if q > limit:
            continue
        helpers = tuple(p for p in helpers if p <= limit)
        children = dict.fromkeys(helpers, ())
        target = BY | {7: Axis((6, 5)), 3: Axis((2,) * i + (1,))}
        assert exit_index(3, Axis((), 1), target[3]) == i
        price, count, used = layer(target, CORE, q, helpers, children)

        # Reuse the cross-row disjointness proof by checking containment
        # in the exact sets of large-prime supports of the former patches.
        old = {2: B, 3: ternary, 5: Axis((0, 0)), 7: Axis((6, j))}
        _, _, former = layer(old, CORE, q, helpers, children)
        assert used <= former and labels.isdisjoint(used)
        labels.update(used)
        assert mass(target) == unit / 3**(i + 1)
        remaining += price * mass(target)
        cuts += (4 - price) * mass(target)
        print(limit, q, price, count)
    assert remaining == base - cuts
    total = old_bound + old_saving - 9 * unit + remaining
    print("depth two", remaining / unit, "gain", old_bound - total)
    print("bound", limit, total, float(total))
    assert total < old_bound
    return total


if __name__ == "__main__":
    small = improve(13, F(161977, 156800), F(19, 78400))
    assert small == F(24989, 24192)
    middle = improve(19, F(3058658885647, 2964061900800), F(49628459, 134730086400))
    assert middle == F(1834928702881, 1778437140480)
    full = improve(47, F(199473760886787172940642350223, 193385471195323855491563520000),
                   F(10597907057, 28158588057600))
    assert full == F(199443691282594773267797652623, 193385471195323855491563520000)
    assert full < F(1031328, 1000000)
