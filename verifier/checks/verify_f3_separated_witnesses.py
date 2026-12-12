"""Separated witnesses for the nine cubic rows of the shared-quartic cover."""

from collections import Counter
from itertools import combinations
from verify_f3_shared_quartics import (
    AXES, DEG, ROOT, build_bank, cap, core, guards, old, panels, split,
)

# Three ternary words, three base-nine words, eight base-27 words.
# Dots separate the digits of a base-27 word. Append zeros on every axis.
DATA = """
2020 0021 1112 21 67 77 26.3 26.3 22 1 21 25 22 22
2002 0221 2201 50 34 06 22 24 24 20 23 0 26.7 23
2012 0111 0112 76 56 83 24 18 21 11 19 13 23 7
0102 2001 2001 42 21 80 20 20 18 21 18 24 19 25
0020 2020 1000 34 31 73 23 23 25 25 16 19 13 19
0212 2011 0222 52 10 50 21 15 15 23 14 21 21 21
1011 2201 2021 74 33 51 25 22 20 22 24 20 20 26.7
1220 0210 2002 06 73 30 16 25 13 15 25 15 14 20
1112 1021 2012 83 15 14 15 17 16 18 22 23 11 24
2121 2212 0022 63 61 33 14 13 19 17 2 22 25 16
2101 0211 0212 16 47 40 19 19 23 12 15 14 24 18
2112 1121 0120 40 16 71 12 14 17 14 13 16 16 13
2210 2122 1022 41 43 63 17 16 26.1 19 9 26.7 15 15
1221 2102 1111 57 26 47 18 21 10 24 17 11 10 14
0110 2112 1211 70 70 13 11 11 14 16 10 17 7 11
1020 1122 2102 12 83 25 13 12 9 13 20 5 18 17
0011 1000 2110 55 42 32 10 10 12 10 12 12 12 12
2122 1202 2121 22 71 57 7 9 11 9 11 8 17 9
0222 1200 0110 35 87 15 9 8 8 8 8 9 2 6
0021 1110 0020 86 77 44 0 0 0 6 7 7 8 3
0101 1012 0202 67 55 62 5 5 7 7 4 6 6 5
1120 2002 1222 66 06 23 6 6 4 26.14 6 10 5 10
1002 0112 2210 45 01 41 8 7 6 0 26.13 4 9 8
1212 1101 0211 23 07 85 4 4 3 5 5 1 4 4
0000 0001 1202 00 85 05 3 3 5 4 3 3 3 2
1201 1002 1011 72 66 01 2 2 2 2 1 2 1 1
2110 2012 1102 85 52 02 1 1 1 3 0 18 0 0
"""


def parse(line):
    low = [tuple(map(int, s if p < 6 else s.split("."))) + (0,)*20
           for p, s in enumerate(line.split())]
    assert len(low) == 14
    assert all(0 <= d < 3**DEG[p] for p, w in enumerate(low) for d in w)
    return low


def hit(x, row):
    for p, v in row.items():
        if x[p][:len(v.word)] != v.word:
            return False
        if v.exit is not None:
            digits = x[p][len(v.word):cap(p, v.word)]
            if next((d for d in digits if d != 3**DEG[p]-1), None) != v.exit:
                return False
    return True


def common(x, y):
    return sum(DEG[p]*next(j for j, (a, b) in enumerate(zip(u, v)) if a != b)
               for p, (u, v) in enumerate(zip(x, y)))


def verify():
    rows = core()
    targets = [s for block, p in zip(panels(), AXES) for s in split(block, p)]
    points = [parse(s) for s in DATA.strip().splitlines()]
    counts = Counter()
    for x in points:
        only, = [r for r in rows+guards(targets) if hit(x, r)]
        assert not any(hit(x, r) for r in old.trim(only))
        depths = tuple(old.t.limits(p, only.get(p, ROOT), old.cutoff)[0]
                       for p in range(14))
        assert sum(d*e for d, e in zip(depths, DEG)) == 3
        counts[depths] += 1
    assert len(counts) == 9 and set(counts.values()) == {3}
    assert max(common(x, y) for x, y in combinations(points, 2)) == 3
    for s in targets:
        pool = build_bank(rows, s)[:81]
        available = [{j for j, f in enumerate(pool) if not any(hit(x, r) for r in f)}
                     for x in points]
        sizes = sorted(map(len, available))
        assert all(n >= j for j, n in enumerate(sizes, 1)), sizes
    print("Verified", len(points), "separated points on", len(targets), "quartic axes")


if __name__ == "__main__":
    verify()
