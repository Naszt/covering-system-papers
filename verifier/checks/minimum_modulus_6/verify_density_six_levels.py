"""Verify the first two levels of the 7- and 11-adic constructions for sigma(6)."""
from fractions import Fraction as F
from math import prod

from verify_density_six_branch_cost import construct
from verify_density_six_five_patches import check_depths, check_partition, exit_index
from verify_density_six_weighted_arrows import Axis, ROOT, arrow, cost, projection

B = Axis((0, 0))
Y = Axis((0,))
BY = {2: B, 5: Y}
U = BY | {7: Axis((5,))}
CORE = (2, 3, 5, 7)
EXTRA = (29, 31, 37, 41, 43, 47)


def mass(target):
    return prod(axis.mass(p) for p, axis in target.items())


def check(family, target, axes):
    assert all(set(row) <= set(axes) for row in family)
    check_depths(family, axes)
    check_partition([projection(row, target) for row in family])
    return cost(family) / mass(target)


def fixed_inputs(target, core, count, expected):
    inputs = construct(target, (), count, core=core)
    check_depths([row for family in inputs for row in family], core)
    assert sum(check(family, target, core) for family in inputs) == expected
    return inputs


def patch(q, target, core, helpers):
    inputs = construct(target, helpers, q - 1, core=core)
    family = arrow(inputs, q)
    relative = check(family, target, core + helpers + (q,))
    assert all(row[q].depths() == (1, None) for row in family)
    print(q, len(family), relative, float(relative), flush=True)
    return family


def support(row):
    return frozenset(p for p, axis in row.items() if p >= 11 and axis != ROOT)


def eleven():
    # Each direct block uses its own interval of 11-exponents.
    direct = []
    for count, word, price in [(7, (), F(21, 2)), (9, (10,), F(75, 4)),
                               (10, (10, 10), F(95, 4))]:
        inputs = fixed_inputs(U, CORE, count, price)
        for j, family in enumerate(inputs):
            axis = Axis(word, j) if count == 10 else Axis(word + (j,))
            direct.extend(row | {11: axis} for row in family)
    check_depths(direct, CORE + (11,))
    assert all(support(row) == {11} for row in direct)

    # The four missing nodes have distinct labels in this priority order.
    priority = (19, 17, 23, 13)
    words = ((7,), (8,), (10, 9), (9,))
    extra_rows = []
    for i, (q, word) in enumerate(zip(priority, words)):
        target = U | {11: Axis(word)}
        family = patch(q, target, CORE + (11,), priority[i+1:] + EXTRA)
        assert all(next(p for p in priority if p in support(row)) == q for row in family)
        extra_rows.extend(family)
    # On U each fixed 11-node has its own verified covering. Check the
    # remaining exits at the two fixed depths and at the recursive tail.
    assert set(words) == {(7,), (8,), (9,), (10, 9)}
    relative = cost(direct + extra_rows) / mass(U)
    return relative, {support(row) for row in extra_rows}


def seven_tail():
    # The two old root-binary terms in the six inputs have weight 4 on B.
    cuts = (
        (13, 4, ROOT, (17, 19)),
        (17, 5, Axis((1,)), (19, 23)),
        (19, 5, Axis((2, 1)), (23,)),
    )
    savings = F(0)
    supports = set()
    removed = set()
    for q, j, ternary, helpers in cuts:
        target = {2: B, 3: ternary, 5: Axis((0, 0)), 7: Axis((6, j))}
        assert exit_index(7, Axis((), j), target[7]) == 1
        assert exit_index(5, Axis((0,), 0), target[5]) == 0
        index = exit_index(3, ROOT if j == 4 else Axis((), 1), ternary)
        assert (j, index) not in removed
        removed.add((j, index))
        family = patch(q, target, CORE, helpers)
        labels = {support(row) for row in family}
        assert all(min(label) == q for label in labels)
        assert not supports.intersection(labels)
        supports.update(labels)
        savings += 4 * mass(target) - cost(family)
    return savings, supports


def main():
    first = fixed_inputs(BY, (2, 3, 5), 5, F(25, 4))
    assert len(first) == 5 and mass(U) == F(1, 140)
    price, head_labels = eleven()
    savings, tail_labels = seven_tail()
    assert head_labels.isdisjoint(tail_labels)
    # The original 7-arrow costs 9/6 on BY. Its first six nodes had
    # relative sum 9. Replace those nodes and deduct the three tail savings.
    total = F(83, 80) - (9 - F(25, 4) - price) * mass(U) - savings
    print("U", price, float(price))
    print("tail savings", savings)
    print("bound", total, float(total))
    assert total == F(517488407348212033, 501657685917696000)
    assert total < F(103156, 100000)


if __name__ == "__main__":
    main()
