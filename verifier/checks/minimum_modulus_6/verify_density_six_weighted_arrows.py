"""Expand the two explicitly ordered arrow expressions and check their leaves."""

from fractions import Fraction as F
from itertools import combinations
from math import prod
from typing import NamedTuple


class Axis(NamedTuple):
    word: tuple = ()
    exit: int | None = None  # (p-1)^n j appended to the fixed word

    def depths(self):
        d = len(self.word)
        return (d, d) if self.exit is None else (d + 1, None)

    def mass(self, p):
        divisor = 1 if self.exit is None else p - 1
        return F(1, p ** len(self.word) * divisor)


ROOT = Axis()


def attach(family, p, axis):
    assert all(p not in leaf for leaf in family)
    return [leaf | {p: axis} for leaf in family]


def arrow(families, p, word=()):
    assert len(families) == p - 1
    return [leaf for j, family in enumerate(families)
            for leaf in attach(family, p, Axis(word, j))]


def cost(family):
    return sum(prod(axis.mass(p) for p, axis in leaf.items()) for leaf in family)


def extend(bank, p, target):
    # Use actual words and recompute costs directly from the resulting leaves.
    words = [target.word[:d] for d in range(len(target.word), -1, -1)]
    copies = [attach(family, p, Axis(w)) for w in words for family in bank]
    if target.exit is not None:
        copies.extend(attach(family, p, target) for family in bank)
    else:
        g = p - 1
        copies.extend(arrow(bank[i:i+g], p, target.word)
                      for i in range(0, len(bank)-g+1, g))
    return sorted(copies, key=cost)


def projection(leaf, target):
    """Restrict one leaf to its target. Return the constrained exit labels."""
    labels = {}
    for p, axis in leaf.items():
        t = target.get(p, ROOT)
        if axis.exit is None:
            assert t.word[:len(axis.word)] == axis.word
        elif axis == t:
            continue
        else:
            assert t.exit is None and axis.word == t.word
            labels[p] = axis.exit
    return labels


def check_patch(family, target):
    # The restricted leaves partition the target up to its zero-measure rays.
    labels = [projection(leaf, target) for leaf in family]
    assert sum(F(1, prod(p-1 for p in row)) for row in labels) == 1
    for a, b in combinations(labels, 2):
        assert any(a[p] != b[p] for p in a.keys() & b.keys())
    return cost(family) / prod(axis.mass(p) for p, axis in target.items())


def separate_moduli(a, b):
    for p in a.keys() | b.keys():
        lo, hi = a.get(p, ROOT).depths()
        other_lo, other_hi = b.get(p, ROOT).depths()
        if (hi is not None and hi < other_lo) or (other_hi is not None and other_hi < lo):
            return True
    return False


def build(target, order, outer):
    bank = [[{}]]
    for p in order:
        bank = extend(bank, p, target.get(p, ROOT))
    return arrow(bank[:outer-1], outer)


if __name__ == "__main__":
    first = {2: Axis((0, 0)), 5: Axis((0,), 0), 7: Axis((4,))}
    second = {2: Axis((0, 0)), 3: Axis((), 1), 5: Axis((0, 0)), 7: Axis((5,))}
    patch1 = build(first, (2, 3, 5, 7), 11)
    assert check_patch(patch1, first) == F(13, 5)
    for helpers, relative, bound in [
        ((11,), F(119, 48), F(69479, 67200)),
        ((11, 17, 19), F(161837, 69120), F(100040237, 96768000)),
    ]:
        patch2 = build(second, (2, 3, 7, 5) + helpers, 13)
        assert check_patch(patch2, second) == relative
        assert all(separate_moduli(a, b) for a, b in combinations(patch1 + patch2, 2))
        assert all(11 in leaf and 13 not in leaf for leaf in patch1)
        assert all(13 in leaf for leaf in patch2)
        removed = F(4, 560) + F(4, 1400)
        assert F(83, 80) - removed + cost(patch1) + cost(patch2) == bound
        print(f"{len(patch1)} + {len(patch2)} disjoint modulus regions, bound {bound}")
