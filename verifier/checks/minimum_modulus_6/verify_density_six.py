"""Exact checks for the 5, 7 and 11 exit constructions at minimum modulus 6."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


# A point records the exit type, independently on axes 2, 3, 5, 7, 11.
# On the 5-axis, 0..3 exit below prefix 0, 4 exits at 4^n0 (n>=1),
# and 5..7 exit at 4^nj (j=1,2,3). These eight cells have unequal mass.
primes = (2, 3, 5, 7, 11)
sizes = (4, 2, 8, 6, 10)
weights = (
    (Fraction(1, 4),) * 4,
    (Fraction(1, 2),) * 2,
    (Fraction(1, 20),) * 5 + (Fraction(1, 4),) * 3,
    (Fraction(1, 6),) * 6,
    (Fraction(1, 10),) * 10,
)


def atom(axis, cells, depth, tail=False):
    """One axis restriction, with either one exponent or every exponent >=depth."""
    return {axis: (tuple(cells), depth, None if tail else depth)}


def combine(*atoms):
    box = {}
    for item in atoms:
        assert box.keys().isdisjoint(item)
        box.update(item)
    return box


def branch(axis, label):
    return atom(axis, [label], 1, tail=True)


one = {}
odd = atom(0, [2, 3], 1)
odd_tail = atom(0, [2, 3], 2, tail=True)
even = atom(0, [0, 1], 1)
quarter = atom(0, [0], 2)
quarter_tail = atom(0, [0], 3, tail=True)
other_quarter = atom(0, [1], 3, tail=True)
five = atom(2, range(4), 1)
deep_five = atom(2, [4], 2, tail=True)
first_inside_five = atom(2, [0], 2, tail=True)


def family(seven=False, eleven=False):
    # The retained 2-, 3- and 5-branches.
    boxes = [combine(branch(1, 0), odd), combine(branch(1, 1), odd_tail),
             other_quarter, combine(deep_five, even)]
    if not seven:
        boxes.append(combine(five, even))
    for label, binary in [(5, quarter), (6, quarter_tail)]:
        boxes.append(combine(branch(2, label), binary))
    for label, binary in enumerate([quarter, quarter_tail]):
        boxes.append(combine(branch(2, 7), branch(1, label), binary))
    if not seven:
        return boxes

    # The six inputs to the 7-adic arrow, splitting the fifth and sixth.
    for label, binary in enumerate([even, quarter, quarter_tail]):
        boxes.append(combine(branch(3, label), five, binary))
    for label, binary in enumerate([quarter, quarter_tail]):
        boxes.append(combine(branch(3, 3), five, branch(1, label), binary))
    boxes.append(combine(branch(3, 5), branch(1, 0), five, even))
    for label, binary in enumerate([one, even, quarter, quarter_tail]):
        inside = atom(2, [label], 2, tail=True)
        if label != 0 or not eleven:
            boxes.append(combine(branch(3, 4), inside, binary))
        boxes.append(combine(branch(3, 5), branch(1, 1), inside, binary))
    if not eleven:
        return boxes

    def term(code):
        x, y, g = map(int, code)
        return combine((one, even, quarter, quarter_tail)[x],
                       (one, five, first_inside_five)[y], (one, branch(3, 4))[g])

    for label, code in enumerate(("221", "321", "121", "021", "211", "311")):
        boxes.append(combine(branch(4, label), term(code)))
    pairs = [("221", "321"), ("121", "021"), ("211", "311"), ("220", "320")]
    for label, pair in enumerate(pairs, start=6):
        for inner, code in enumerate(pair):
            boxes.append(combine(branch(4, label), branch(1, inner), term(code)))
    return boxes


def verify(boxes, expected):
    # The exit-cell masses must coincide with the complete reciprocal sums.
    degree_boxes = []
    covered = set()
    density = Fraction(0)
    for box in boxes:
        intervals = []
        axes = []
        mass = Fraction(1)
        for i, p in enumerate(primes):
            cells, lo, hi = box.get(i, (range(sizes[i]), 0, 0))
            factor = Fraction(1, p**lo)
            if hi is None:
                factor *= Fraction(p, p - 1)
            assert factor == sum(weights[i][j] for j in cells)
            intervals.append((lo, hi))
            axes.append(cells)
            mass *= factor
        degree_boxes.append(intervals)
        covered.update(product(*axes))
        density += mass
    for left, right in combinations(degree_boxes, 2):
        assert any((b is not None and b < c) or (d is not None and d < a)
                   for (a, b), (c, d) in zip(left, right))
    assert min(prod(p**lo for p, (lo, _) in zip(primes, row))
               for row in degree_boxes) == 6
    assert len(covered) == prod(sizes) and density == expected
    print(f"{len(boxes)} exponent regions, {len(covered)} exit cells, density {density}")


if __name__ == "__main__":
    verify(family(), Fraction(17, 16))
    verify(family(seven=True), Fraction(83, 80))
    verify(family(seven=True, eleven=True), Fraction(497, 480))
