"""Reassemble four price-five cuts. No solver or floating-point comparison."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from verify_density_six_descendants import SCALE, bank_solver, heads

BASE = F(
    165801967014343286801917715693027951230449974116966342668485707870203765852380217525343,
    160825608656913473526692918163305071308744596852485734704782028383305062657556480000000)

# Keyed by odd axes and demand. Each nonzero state gives axis-count pairs.
TABLES = {
    ((3, 5, 7, 11, 13), 24): ((3,5,7), F(2315597,25200), """
41 32 41 22 41 22 41 22 41 22 41 13 12 13 12 12
21 21 12 1121 41 31 1121 13 12 13 41 21 21 21 21 12
12 12 12 05 41 03 41 21 03 02 0121 0121 03 02 0121 03
41 02 0111 02 21 21 02 21 03 02 02 02 12 0111 03 11
11 11 21 02 0111 02 21 05 04 31 04 21 03 21 03 03
03 21 03 02 03 11 02 11 02 02 02 02 02 02 02 02
02 03 02 11 11 01 02 02 02 02 02
"""),
    ((3, 5, 7, 11, 13), 30): ((5,), F(1113683,7200), """
42 32 32 22 22 2131 31 13 41 12 13 22 41 12 41 13
41 31 13 12 1121 12 12 07 06 05 05 0121 0121 04 21 12
0111 0111 03 21 02 11 02 0111 0111 0111 03 11 03 11 02
"""),
    ((3, 5, 7, 11, 13), 28): ((3,5,7), F(5015201,37800), """
41 32 41 22 41 31 31 22 41 31 31 14 41 13 41 22
41 21 31 22 1121 31 41 14 41 13 41 21 21 21 12 12
12 12 12 07 41 04 31 22 0121 22 21 22 41 22 31 02
0111 0111 03 02 02 11 11 02 02 11 02 03 41 0111 03 11
21 11 11 0111 21 11 21 07 41 31 31 04 0121 04 21 04
04 04 03 12 0211 0111 03 21 21 11 11 11 02 11 02 0111
03 0111 03 11 0111 11 11 03 02 11 02
"""),
    ((3, 5, 7, 11), 23): ((5,7,11), F(213679,2310), """
32 32 22 22 22 22 31 31 13 13 13 12 31 31 12 1121
1121 13 13 13 12 12 31 1121 12 1121 05 04 04 0121 04 04
21 21 21 03 03 03 11 11 02 02 02 02 03 03 03 11
11 02 02 02 02
"""),
    ((3, 5, 7, 11), 28): ((3,5,7), F(184169,1260), """
32 22 22 23 22 13 1131 1121 12 12 1121 13 13 13 31 12
1121 07 05 22 21 04 31 12 03 21 02 0111 02 02 03 02
02 12 02 06 05 05 21 0121 03 0211 03 03 02 11 02 12
03 02 02 02 02
"""),
    ((3, 5, 7, 11, 13, 17), 26): ((5,), F(11719901,115200), """
51 41 51 32 51 41 51 23 51 41 41 31 51 31 41 13
51 41 51 12 1131 31 1131 12 12 12 41 31 12 41 41 13
13 41 13 31 13 31 13 12 12 1121 12 31 31 12 12 05
04 41 04 05 04 31 04 04 04 21 03 21 03 21 03 0111
03 0111 03 0111 03 0111 03 11 11 02 03 02 02 02 02 0111
03 0111 03 0111 03 0111 03 11 11 02 11 02 02 02 02
"""),
    ((3, 5, 7, 11, 13, 17), 30): ((5,), F(4139197,28800), """
51 42 41 32 51 3141 41 23 51 41 51 2131 2131 22 51 14
13 14 51 31 12 13 31 12 12 41 13 12 12 41 12 14
14 13 1141 31 31 13 31 1121 1121 13 13 12 12 12 12 06
51 05 41 05 31 05 31 0121 0121 0121 0121 04 04 21 04 04
12 05 03 0111 0111 03 0111 21 21 21 03 11 11 02 11 04
0211 0111 04 0111 0111 03 0111 02 02 03 03 11 11 02 11
"""),
}


def cost(axes, depths, k):
    expand, expected, code = TABLES[axes, k]
    widths = [(1,) + (p,)*expand.count(p) + (p-1,) for p in axes]
    states = list(product(*(range(len(w)) for w in widths)))
    need = Counter({states[0]: k})
    for s, word in zip(states[1:], code.split(), strict=True):
        if word == "-":
            continue
        for i, n in zip(map(int, word[::2]), map(int, word[1::2]), strict=True):
            assert s[i] and n
            need[s] += n*widths[i][s[i]]
            target = list(s)
            target[i] -= 1
            need[tuple(target)] -= n
    total = mass = F()
    for s in states:
        w = prod(prod(a[:j+1]) for j, a in zip(s, widths))
        free = [range(depths.get(r, 0)+1) if not j else (0,) for r,j in zip(axes,s)]
        choices = sorted(b*prod(p**e for p,e in zip(axes,ex))
                         for b in (1,1,2,4) for ex in product(*free))
        assert 0 <= need[s] <= len(choices)
        mass += F(need[s], w)
        total += F(sum(choices[:need[s]]), w)
    assert mass == k and total == expected
    return total


def savings():
    rows = {"pair31": (13,31), "pair29": (13,29), "tail29": (29,),
            "inside17": (17,31)}
    delta = F()
    for name, d, core, q, h, plan, den in heads():
        if name not in rows:
            continue
        rest = core + tuple(p for p in h if p not in plan)
        axes = tuple(sorted(p for p in rest if 2 < p <= 31))
        assert d[2] == 2 and not set(axes).intersection(plan)
        assert tuple(sorted({q} | {p for p in core if p > 11})) == rows.pop(name)
        assert set(axes) - set(d) <= {13,17}
        old = bank_solver(d, core, 66, True)(rest)
        for k, weight in [(q-1-len(plan), 1), (q-1, q-1)]:
            a, b = F(old[k], SCALE), cost(axes, d, k)
            assert b < a
            print(name, k, a, b, a-b)
            delta += (a-b)/(den*q*weight)
    assert not rows
    return delta


if __name__ == "__main__":
    gain = savings()
    print(gain, float(gain), BASE-gain, float(BASE-gain))
    assert gain == F(81052657963007, 10031083673554944000)
    assert BASE-gain < F(1030934494227, 10**12)
    start_cost, end_cost = BASE,BASE-gain
