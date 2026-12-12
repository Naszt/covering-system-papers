"""A recurring 4 by 6 array for the first seven 11-adic inputs."""
from fractions import Fraction as F
from itertools import combinations, product

from verify_density_six_levels import CORE, EXTRA, U, fixed_inputs, mass
from verify_density_six_nested import layer
from verify_density_six_weighted_arrows import Axis

# i selects an 11-child.  x and y select exits below 5_0 and 7_5.
# A star (None) fixes just the initial digit.  The binary choices
# B, B', A, 1 have disjoint exponent ranges 2, >=3, 1, 0.
STAR = None
WEIGHTS = (1, 1, 2, 4)
COLS, ROWS, TERNARY = range(4), range(6), range(3)


def cells(i, x=STAR, y=STAR):
    return set(product([i], COLS if x is STAR else [x], ROWS if y is STAR else [y]))


def fill(required, entries):
    # The ternary prefix here is local to this layer.  Projection onto
    # the target erases the binary constraint and keeps the selected cells.
    missing = required.copy()
    used = set()
    amount = F()
    for word, i, x, y, binary in entries:
        indices = binary, x is not STAR, y is not STAR
        assert indices not in used
        used.add(indices)
        block = {(word, *cell) for cell in cells(i, x, y)}
        assert block <= missing
        missing -= block
        amount += F(len(block) * WEIGHTS[binary], 24)
    return missing, amount


def grid():
    # Depth 0.
    start = {((), i, x, y) for i, x, y in product(range(7), COLS, ROWS)}
    zero = []
    for b in range(3):
        zero.extend([((), b, STAR, STAR, b), ((), 3, b, STAR, b),
                     ((), 4, STAR, b, b), ((), 4, b, 3, b)])
    left, price0 = fill(start, zero)
    # Depth 1. The entry with binary index 3 in the full array is the cut.
    first = []
    for j in TERNARY:
        first.extend([((j,), 5, STAR, STAR, (0, 3, 1)[j]),
                      ((j,), 3, 3, STAR, j), ((j,), 4, STAR, 4, j),
                      ((j,), 4, 3, 3, j)])
    first.extend([((0,), 6, STAR, STAR, 2), ((0,), 4, STAR, 5, 3)])
    pending = {((j,), *cell) for _, *cell in left for j in TERNARY}
    left, price1 = fill(pending, first)
    cut = ((1,), 5, STAR, STAR, 3)
    assert first.count(cut) == 1
    assert fill(pending, [e for e in first if e != cut])[0] == (
        left | {((1,), *cell) for cell in cells(5)}
    )
    assert left == {((j,), *cell) for j in (1, 2)
                    for cell in cells(6) | cells(4, STAR, 5)}
    # At each depth >= 2 suppress the common prefix of repeated twos.
    repeat = []
    for j in TERNARY:
        repeat.extend([((1, j), 6, STAR, STAR, j), ((1, j), 4, STAR, 5, j)])
    for b in COLS:
        repeat.extend([((2, 0), 6, b, STAR, b), ((2, 0), 4, b, 5, b)])
    pending = {(w + (j,), *cell) for w, *cell in left for j in TERNARY}
    again, price2 = fill(pending, repeat)
    assert again == {((2,) + w, *cell) for w, *cell in left}
    assert (price0, price1, price2) == (F(35, 6), F(21, 2), F(7))
    total = price0 + price1 / 3 + price2 / 6
    assert total == F(21, 2)
    return total


def strip():
    # A width-four strip has no extra 7-axis. Check it for each fixed
    # 7-depth before inserting the independent new-prime replacements.
    def cover(pending, entries):
        used = set()
        price = F()
        for word, i, x, b in entries:
            key = x is not STAR, b
            assert key not in used
            used.add(key)
            block = {(word, i, a) for a in (COLS if x is STAR else [x])}
            assert block <= pending
            pending -= block
            price += F(len(block) * WEIGHTS[b], 4)
        return pending, price

    def grow(left):
        return {(w + (j,), i, a) for w, i, a in left for j in TERNARY}

    zero, first, repeat = [], [], []
    for b in TERNARY:
        zero.extend([((), b, STAR, b), ((), 3, b, b)])
        first.extend([((b,), 4, STAR, (0, 3, 1)[b]), ((b,), 3, 3, b)])
        repeat.append(((1, b), 5, STAR, b))
    first.append(((0,), 5, STAR, 2))
    repeat.extend([((2, 0), 5, b, b) for b in COLS])
    left, p0 = cover(set(product([()], range(6), COLS)), zero)
    left, p1 = cover(grow(left), first)
    assert left == set(product([(1,), (2,)], [5], COLS))
    again, p2 = cover(grow(left), repeat)
    assert again == {((2,) + w, i, a) for w, i, a in left}
    assert ((1,), 4, STAR, 3) in first
    assert ((2, 0), 5, 3, 3) in repeat
    assert (p0, p1, p2) == (5, 9, 6)
    assert p0 + p1 / 3 + p2 / 6 == 9


def tails(limit):
    from verify_density_six_five_patches import exit_index
    strip()
    saved = F()
    labels = set()
    for q, word, ternary, helpers, divisor in [
        (13, (6, 4), (1,), (19, 17), 3),
        (17, (6, 6, 4), (1,), (23, 19), 21),
        (19, (6, 5), (2, 0), (23,), 45),
    ]:
        if q > limit:
            continue
        five = Axis((0, 3)) if q == 19 else Axis((0,))
        if q == 19:
            # Only the first term of the last column 5_0 5_3^up.
            assert exit_index(5, Axis((0,), 3), five) == 0
        target = U | {7: Axis(word), 3: Axis(ternary), 5: five}
        assert mass(target) == F(1, 980 * divisor)
        helpers = tuple(p for p in helpers if p <= limit)
        rate, size, used = layer(target, CORE, q, helpers, dict.fromkeys(helpers, ()))
        assert all(min(s) == q and (23 not in s or s.intersection({17, 19}))
                   for s in used)
        assert used.isdisjoint(labels)
        # The supports of the earlier depth-two patches (section 13)
        # are unchanged, so the earlier head compatibility check applies.
        assert used == {frozenset([q] + list(subset)) for n in range(len(helpers)+1)
                        for subset in combinations(helpers, n)}
        labels.update(used)
        saved += (4 - rate) * mass(target)
        print("tail", limit, q, rate, size)
    return saved


def bound(limit, r):
    result = F(83, 80) - (F(11, 4) - r) / 140 - tails(limit)
    print("bound", limit, result, float(result), flush=True)
    return result


def main():
    short = bound(13, F(69, 32))
    medium = bound(19, (F(21, 2) + F(17803, 5120) + F(8371, 2560)
                        + F(83, 32) + F(95, 40)) / 11)
    assert short == F(24989, 24192) - F(1, 3920)
    assert medium == F(3057692778263, 2964061900800)
    direct = grid()
    fixed_inputs(U, CORE, 10, F(95, 4))
    target = U | {3: Axis((1,)), 11: Axis((5,))}
    assert mass(target) == F(1, 4620)
    children = {37: (47, 43, 41), 31: (47, 43, 41), 29: (47, 43, 41)}
    u, count, labels = layer(target, CORE + (11,), 23, (13,) + EXTRA, children)
    # The old 19,17 rows contain 19 or 17. The 13 row avoids 23.
    # The depth-two 7-adic replacements with 23 contain 17 or 19.
    assert all(23 in s and not s.intersection({17, 19}) for s in labels)
    print("patch", count, u, float(u), flush=True)

    # Unchanged rows from sections 10 and 13.
    r19 = F(6146492158312937593, 1958064120004608000)
    r17 = F(3378996291807906107, 1119302735265792000)
    r13 = F(83, 32)
    second = F(146173786801, 17239951872)
    r = (direct + (u - 4) / 3 + r19 + r17 + r13 + F(95, 40)) / 11
    total = F(81, 80) + (F(1, 4) + r) / 140 + (second - 6) / 980 + F(3, 5880)
    previous = F(199443691282594773267797652623, 193385471195323855491563520000)
    old_u = F(15458539, 4080384)
    old_v = F(21022042620866161723, 4720000872609792000)
    saving = ((4 - u) / 3 - (4 - old_u) / 15 - (5 - old_v) / 11) / 1540
    assert previous - saving == total < previous
    print("U", r, float(r))
    print("saving", saving, float(saving))
    print("intermediate", total, float(total))
    full = bound(47, r)
    assert full == F(109857312090681348714379769, 106548468978139865284608000)
    assert full < F(1031055, 1000000) < total < medium < short
    print("net gain", previous - full)


if __name__ == "__main__":
    main()
