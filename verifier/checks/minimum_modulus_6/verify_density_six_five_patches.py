"""Check five local replacements in the minimum-modulus-six construction."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import prod

from verify_density_six_weighted_arrows import Axis, ROOT, cost, projection


@dataclass(frozen=True)
class Term:
    weight: F
    prime: int = 0
    branches: tuple = ()


def extend_bank(bank, p, target, limit):
    candidates = []
    for depth in range(len(target.word), -1, -1):
        axis = Axis(target.word[:depth])
        for term in bank:
            candidates.append(Term(axis.mass(p) * term.weight, p, ((axis, term),)))
    if target.exit is not None:
        for term in bank:
            candidates.append(Term(target.mass(p) * term.weight, p, ((target, term),)))
    else:
        width = p - 1
        for i in range(0, len(bank) - width + 1, width):
            children = tuple((Axis(target.word, j), bank[i+j]) for j in range(width))
            weight = sum(axis.mass(p) * t.weight for axis, t in children)
            candidates.append(Term(weight, p, children))
    return sorted(candidates, key=lambda t: t.weight)[:limit]


def leaves(term):
    if not term.branches:
        yield {}
    for axis, child in term.branches:
        for row in leaves(child):
            assert term.prime not in row
            yield row | {term.prime: axis}


def check_partition(rows):
    """Every common exit splits into all labels, down to one unrestricted leaf."""
    if len(rows) == 1 and not rows[0]:
        return
    common = set.intersection(*(set(row) for row in rows))
    assert common
    p = max(common)
    groups = [[] for _ in range(p-1)]
    for row in rows:
        groups[row[p]].append({k: v for k, v in row.items() if k != p})
    assert all(groups)
    for group in groups:
        check_partition(group)


def check_depths(family, axes):
    boxes = [tuple(row.get(p, ROOT).depths() for p in axes) for row in family]
    assert len(set(boxes)) == len(boxes)
    for column in zip(*boxes):
        for (lo, hi), (other_lo, other_hi) in combinations(set(column), 2):
            assert (hi is not None and hi < other_lo
                    or other_hi is not None and other_hi < lo)


B = Axis((0, 0))
T = Axis((0,), 0)
S = Axis((), 1)
S1 = Axis((1,))
Y0 = Axis((0, 0))
Y1 = Axis((0, 4, 0))
G4, G5 = Axis((4,)), Axis((5,))
G64, G65 = Axis((6, 4)), Axis((6, 5))

# First dividing prime in (17, 23, 13, 19, 11) identifies the row.
PATCHES = (
    (17, {2:B, 5:Y0, 7:G64}, (2,5,7,3,11,37,31,13,41,29,19,23),
     F(1,4900), F(360680434469,122624409600)),
    (23, {2:B, 3:S1, 5:Y0, 7:G65}, (2,3,5,7,13,11,41,19,37,29,31),
     F(1,14700), F(63188779487,19707494400)),
    (13, {2:B, 3:S, 5:Y0, 7:G5}, (3,2,7,5,11,31,41,37,29,19),
     F(1,1400), F(2502301337,1045094400)),
    (19, {2:B, 3:S1, 5:Y1, 7:G5}, (2,3,5,7,31,11,37,41,29),
     F(1,10500), F(579106453,186624000)),
    (11, {2:B, 5:T, 7:G4}, (2,3,5,7),
     F(1,560), F(13,5)),
)


def exit_index(p, source, part):
    """An entire old exit, or a single old leaf at a specific repetition count."""
    if part == source:
        return None
    n = len(part.word) - len(source.word) - 1
    assert source.exit is not None and n >= 0
    assert part == Axis(source.word + (p-1,) * n + (source.exit,))
    return n


def check_source_cuts():
    pieces = {4: [], 5: []}
    for _, target, _, _, _ in PATCHES:
        assert target[2] == B
        j = target[7].word[-1]
        source = {5: T, 7: Axis((), j)}
        if j == 5:
            source[3] = S
        assert set(target) == {2, *source}
        pieces[j].append({p: exit_index(p, axis, target[p]) for p, axis in source.items()})
    for rows in pieces.values():
        for left, right in combinations(rows, 2):
            assert any(left[p] is not None and right[p] is not None
                       and left[p] != right[p] for p in left)


def main():
    check_source_cuts()
    total = F(83, 80)
    earlier = set()
    for q, target, order, mass, relative in PATCHES:
        assert len(set(order)) == len(order) and q not in order
        assert set(target) <= set(order) and not earlier.intersection(order)
        assert prod(axis.mass(p) for p, axis in target.items()) == mass
        bank = [Term(F(1))]
        for p in order:
            bank = extend_bank(bank, p, target.get(p, ROOT), 40)
        assert len(bank) >= q-1
        family = [row | {q: Axis((), j)} for j, t in enumerate(bank[:q-1])
                  for row in leaves(t)]
        check_depths(family, (*order, q))
        check_partition([projection(row, target) for row in family])
        assert all(row[q].depths() == (1, None) for row in family)
        assert cost(family) == mass * relative
        total -= mass * (4-relative)
        earlier.add(q)
        print(q, len(family), relative)
    assert total == F(419166210319324903, 405580234752000000)
    assert total < F(2067, 2000) < F(100040237, 96768000)
    print("bound", total)


if __name__ == "__main__":
    main()
