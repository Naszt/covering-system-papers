"""Generate and check the finite degree-seven covering of F_2[x]."""

import argparse
from collections import defaultdict
from itertools import product
from math import prod
from typing import NamedTuple


class Axis(NamedTuple):
    word: tuple = ()
    exit: int | None = None


ROOT = Axis()
X, Y, Z = "X", "Y", "Z"
U, V = "U", "V"
W = ["W1", "W2", "W3"]
R = [f"R{i}" for i in range(1, 7)]
S = [f"S{i}" for i in range(1, 9)]
DEG = {X: 1, Y: 1, Z: 2, U: 3, V: 3, **dict.fromkeys(W, 4),
       **dict.fromkeys(R, 5), **dict.fromkeys(S, 6)}
LOW = (X, Y, Z)


def fixed(w):
    return Axis(tuple(map(int, w)))


def arrow(w, j=0):
    return Axis(tuple(map(int, w)), j)


def xy(a=ROOT, b=ROOT):
    return {p: v for p, v in ((X, a), (Y, b)) if v != ROOT}


def attach(family, p, axis):
    assert all(p not in row for row in family)
    return [row | {p: axis} for row in family]


def z_arrow(groups, w=""):
    assert len(groups) == 3
    return [leaf for j, g in enumerate(groups) for leaf in attach(g, Z, arrow(w, j))]


def split(p, groups, w=()):
    assert len(groups) == 2**DEG[p]
    return [leaf for j, g in enumerate(groups)
            for leaf in attach(g, p, Axis(w + (j,)))]


def grow(bank, order, counts):
    for p, expected in zip(order, counts, strict=True):
        q = 2**DEG[p]
        added = [split(p, bank[i:i+q]) for i in range(0, len(bank)-q+1, q)]
        bank = bank + added
        assert len(bank) == expected
    return bank


def two_levels(p, good, bank):
    q = 2**DEG[p]
    assert len(good) >= q-1 and len(bank) >= q
    return (
        [leaf for j, g in enumerate(good[:q-1]) for leaf in attach(g, p, Axis((j,)))]
        + split(p, bank[:q], (q-1,)))


def early(u, v):
    a, t = fixed(u), fixed(v)
    a1 = fixed(u[:1])
    f1 = [xy(a, arrow(v+"0")), xy(arrow(u), fixed(v+"1"))]
    f2 = [xy(arrow(u+"0"), t), xy(fixed(u+"1"), arrow(v+"0")),
          xy(arrow(u+"1"), arrow(v+"1"))]
    mid = [[xy(a1, arrow(v))], [xy(a, t)], [xy(a, arrow(v))]]
    deep = [[xy(arrow(u))], [xy(arrow(u), t)], [xy(arrow(u), arrow(v))]]
    return f1, f2, mid, deep


def b1(u, v):
    f1, f2, mid, deep = early(u, v)
    return (attach(f1, Z, fixed("0")) + attach(f2, Z, fixed("1"))
            + z_arrow(mid, "2") + z_arrow(deep, "3"))


def b8(u, v):
    f1, f2, mid, deep = early(u, v)
    g1 = [xy(fixed(u), fixed(v+"0")), xy(fixed(u[:1]), fixed(v+"10")),
          xy(ROOT, arrow(v+"11"))]
    g2 = [xy(fixed(u+"0"), fixed(v)), xy(arrow(u+"1"))]
    last = [[xy(ROOT, arrow(v))], [xy(fixed(u[:1]), fixed(v))], [xy(fixed(u))]]
    return [f1, f2, g1, g2, z_arrow(mid), z_arrow(deep), z_arrow(last)]


def ancestors(w):
    return [fixed(w[:i]) for i in range(len(w)+1)] + [arrow(w)]


def h16(u, v):
    a, b = ancestors(u), ancestors(v)
    direct = [[xy(a[i], b[j])] for i, j in
              [(0,3),(1,3),(2,3),(3,0),(3,1),(3,2),(3,3),(1,2),(2,1),(2,2)]]
    groups = [[(1,0),(0,1),(1,1)], [(2,0),(0,2),(2,2)], [(1,2),(2,1),(3,3)],
              [(0,3),(1,3),(2,3)], [(3,0),(3,1),(3,2)]]
    return direct + [z_arrow([[xy(a[i], b[j])] for i, j in g]) for g in groups]


def bank32(u, v, i):
    a = [[xy(x, y)] for x in ancestors(u) for y in ancestors(v)]
    return a + [attach(g, Z, arrow("", i)) for g in a]


def bank64(u, v, k):
    a = [[xy(x, y)] for x in ancestors(u) for y in ancestors(v)]
    return ([attach(g, Z, fixed(str(k))) for g in a] + a
            + [z_arrow(a[i:i+3], str(k)) for i in range(0, 15, 3)])


# The finite 23-class table in the paper, with the low digit first on each axis.
TABLE23 = [[(3,0,0),(4,0,4),(5,0,12)],
           [(2,1,2),(3,1,5),(4,1,9),(5,1,28)],
           [(1,2,1),(2,1,3),(3,2,6),(4,1,1),(5,2,28)],
           [(0,0,0),(1,7,1),(2,3,3),(3,6,2),(4,3,1)],
           [(0,4,0),(1,12,1),(2,2,2),(3,10,2)], [(0,12,0),(1,28,0)]]


def last_block():
    def word(n, bits):
        return Axis((1, 1) + tuple((bits >> j) & 1 for j in range(n)))
    return [xy(word(a, r), word(b, s)) for a, line in enumerate(TABLE23)
            for b, r, s in line]


def matches(axis, digits, later, last):
    w = axis.word
    if digits[:len(w)] != w:
        return False
    if axis.exit is None:
        return True
    return next((j for j in digits[len(w):] if j != last), later) == axis.exit


def check_cover(target, families):
    # Beyond every fixed word, only the first digit other than q-1 matters.
    # The all-(q-1) rays are handled separately by the finite pure-power classes.
    for family in families:
        axes = [set(row.get(p, ROOT) for row in [target, *family]) for p in LOW]
        profiles = []
        for p, options in zip(LOW, axes):
            h = max(len(axis.word) for axis in options)
            q = 2**DEG[p]
            profiles.append({frozenset(a for a in options if matches(a, w, j, q-1))
                             for w in product(range(q), repeat=h) for j in range(q-1)})
        for active in product(*profiles):
            def hit(row):
                return all(row.get(p, ROOT) in s for p, s in zip(LOW, active))
            if hit(target):
                assert any(hit(row) for row in family), (target, family)


def min_degree(row):
    return sum(DEG[p] * (len(a.word) + (a.exit is not None)) for p, a in row.items())


def build():
    targets, body = [], []

    def add(u, v, extra, p, seed, bank, good):
        target = xy(fixed(u), fixed(v)) | extra
        targets.append(target)
        check_cover(target, seed)
        body.extend(two_levels(p, good, bank))

    target = xy(fixed("00"), fixed("0"))
    targets.append(target)
    family = b1("00", "0")
    check_cover(target, [family])
    body.extend(family)
    for u, v, p in [("00","1",U), ("01","0",V)]:
        good = b8(u, v)
        bank = good + [[xy(fixed(u[:1]))]]
        add(u, v, {}, p, bank, bank, good)
    for (u, v), p in zip([("10","10"),("10","11"),("11","00")], W):
        good = h16(u, v)
        bank = good + [[{}]]
        add(u, v, {}, p, bank, bank, good)
    for (u, v, i), p in zip([(u,v,i) for u,v in [("01","1"),("10","0")]
                              for i in range(3)], R):
        seed = bank32(u, v, i)
        bank = grow(seed, [W[0], W[1], U, V, W[2]], [25,26,29,32,34])
        good = [g for g in bank if min(map(min_degree,g)) >= 2]
        assert len(good) == 31
        add(u, v, {Z:arrow("", i)}, p, seed, bank, good)
    for (u, v, k), p in zip([(u,v,k) for u,v in [("11","01"),("11","10")]
                              for k in range(4)], S):
        seed = bank64(u, v, k)
        bank = grow(seed, R + [U, *W, V], [38,39,40,41,42,43,48,51,54,57,64])
        good = [g for g in bank if min(map(min_degree,g)) >= 1]
        assert len(good) == 63
        add(u, v, {Z:fixed(str(k))}, p, seed, bank, good)
    last = xy(fixed("11"), fixed("11"))
    targets.append(last)
    check_cover(last, [last_block()])
    body.extend(last_block())
    check_cover({}, [targets])
    return body


def ray(p, word):
    end = 2**DEG[p] - 1
    while word and word[-1] == end:
        word = word[:-1]
    return word


def cutoffs(body):
    rays = defaultdict(set)
    for row in body:
        for p, a in row.items():
            if a.exit is not None:
                assert p in LOW
                rays[p].add(ray(p, a.word))
    return {(p, w): (7+DEG[p]-1)//DEG[p]+i for p in LOW
            for i, w in enumerate(sorted(rays[p], key=lambda w: (len(w), w)))}


def words_for(p, axis, bounds):
    if axis.exit is None:
        return [axis.word]
    stop = bounds[p, ray(p, axis.word)] - len(axis.word)
    return [axis.word + (2**DEG[p]-1,) * n + (axis.exit,) for n in range(stop)]


def get_row(body, index):
    """One-based index, first body leaves, then the pure-power guards."""
    if index < 1:
        raise ValueError("row index must be positive")
    bounds = cutoffs(body)
    for row in body:
        count = prod(bounds[p, ray(p, a.word)] - len(a.word)
                     for p, a in row.items() if a.exit is not None)
        if index <= count:
            result = {}
            for p, a in reversed(list(row.items())):
                words = words_for(p, a, bounds)
                next_index, digit = divmod(index-1, len(words))
                result[p] = words[digit]
                index = next_index+1
            return result
        index -= count
    for (p, w), d in bounds.items():
        if index == 1:
            return {p: w + (2**DEG[p]-1,) * (d-len(w))}
        index -= 1
    raise ValueError("row index exceeds certificate size")


def multiply(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return value


def divide(a, b):
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        a ^= b << shift
        quotient ^= 1 << shift
    return quotient, a


def bezout(a, b):
    u, v = 1, 0
    while b:
        q, r = divide(a, b)
        a, b = b, r
        u, v = v, u ^ multiply(q, v)
    assert a == 1
    return u


def prime_labels():
    polys = []
    for f in range(2, 128):
        if all(divide(f, g)[1] for g in polys if 2*(g.bit_length()-1) <= f.bit_length()-1):
            polys.append(f)
    labels = {}
    for d in range(1, 7):
        primes = [f for f in polys if f.bit_length()-1 == d]
        names = [p for p in DEG if DEG[p] == d]
        assert len(primes) == (2,1,2,3,6,9)[d-1] and len(names) <= len(primes)
        labels.update(zip(names, primes))
    return labels


def polynomial_row(row, primes):
    value, modulus = 0, 1
    local = []
    for p, w in row.items():
        f = primes[p]
        m, a = 1, 0
        for digit in w:
            assert 0 <= digit < 2**DEG[p]
            a ^= multiply(digit, m)
            m = multiply(m, f)
        correction = divide(multiply(value ^ a, bezout(modulus, m)), m)[1]
        value ^= multiply(modulus, correction)
        modulus = multiply(modulus, m)
        local.append((a, m))
    assert value.bit_length() < modulus.bit_length()
    assert all(divide(value, m)[1] == a for a, m in local)
    return value, modulus


def verify(body):
    bounds = cutoffs(body)
    seen = set()
    minimum, maximum = 1000, 0
    high = list(DEG)[3:]
    assert len(bounds) == 14 and set().union(*(row.keys() for row in body)) == set(DEG)
    for row in body:
        assert len(row) >= 2 or all(p not in LOW for p in row)
        fixed_high = tuple((p, len(row[p].word)) for p in high if p in row)
        assert all(d in (1, 2) and row[p].exit is None for p, d in fixed_high)
        high_degree = sum(DEG[p]*d for p, d in fixed_high)
        depths = []
        for p in LOW:
            a = row.get(p, ROOT)
            d = len(a.word)
            if a.exit is None:
                depths.append((d,))
            else:
                v = ray(p, a.word)
                upper = bounds[p, v]
                assert upper > d
                last = (2**DEG[p] - 1,)
                assert a.word + last * (upper-d) == v + last * (upper-len(v))
                depths.append(range(d+1, upper+1))
        for a, b, c in product(*depths):
            key = (fixed_high, a, b, c)
            assert key not in seen, key
            seen.add(key)
            deg = high_degree + a+b+2*c
            minimum, maximum = min(deg, minimum), max(deg, maximum)
    for (p, w), d in bounds.items():
        key = ((), *(d if axis == p else 0 for axis in LOW))
        assert key not in seen and d >= len(w)
        seen.add(key)
        minimum = min(d*DEG[p], minimum)
        maximum = max(d*DEG[p], maximum)
    assert minimum == 7
    assert (len(body), len(seen), maximum) == (45407, 277293, 48)
    print("pure-power cutoff depths", {p: [d for (q,_),d in bounds.items() if q==p] for p in LOW})
    print("body families", len(body), "finite classes", len(seen),
          "degree range", (minimum, maximum))
    return len(seen), minimum, maximum


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, help="print a one-based certificate row as polynomial coefficient bits")
    args = parser.parse_args()
    body = build()
    size, _, _ = verify(body)
    primes = prime_labels()
    for index in (1, size - 14, size):
        polynomial_row(get_row(body, index), primes)
    if args.row is not None:
        row = get_row(body, args.row)
        a, modulus = polynomial_row(row, primes)
        print(f"row {args.row}: residue={a:#x}, modulus={modulus:#x}, prefixes={row}")
