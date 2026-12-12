"""Repack the children of 23 under U 11_5 3_1. Exact arithmetic only."""
from collections import Counter
from itertools import product
from fractions import Fraction as F
from math import prod
from verify_density_six_descendants import CORE, EXTRA, PLANS, SCALE, bank_solver

BASE = F(
    165802319416789406644471449916779277826612252589202909268602346443953606586149257397343,
    160825608656913473526692918163305071308744596852485734704782028383305062657556480000000)
DEPTHS = {2:2, 3:1, 5:1, 7:1, 11:1}
# Nonzero states in lexicographic order, each pair = axis index, count.
TABLES = [
    (31, 26, False, F(11818799,118272), """
61 51 51 41 42 41 41 32 32 51 51 41 3141 41 42 22
23 22 51 41 22 41 41 31 2131 22 31 41 22 41 22 13
13 13 13 41 13 12 41 12 31 13 13 41 13 41 13 1121
12 12 13 21 1121 12 41 31 12 1121 11 21 11 12 11 05
05 05 06 03 06 41 41 05 05 05 05 03 05 31 05 21
04 21 05 03 0121 21 0121 21 04 21 21 03 0121 0121 0121 0111
0111 03 0111 03 0111 12 03 11 0111 0111 03 03 03 03 03 02
11 02 0111 21 03 21 03 02 11 02 11 11 11 11 11
"""),
    (31, 30, True, F(88807223,633600), """
61 51 61 42 61 51 51 32 32 32 32 32 32 32 32 22
23 22 23 23 23 22 2141 2131 2131 2131 2131 31 31 31 31 13
13 51 13 13 12 41 41 12 12 12 12 13 13 13 13 22
12 22 12 41 12 41 12 12 12 12 12 41 41 41 41 13
14 13 13 13 41 41 41 31 31 31 31 13 13 13 13 12
1121 12 1121 13 41 13 22 12 12 12 12 12 12 12 12 07
06 05 07 41 06 06 05 05 05 05 05 05 05 05 05 0121
04 0121 0221 05 04 0121 04 04 04 04 04 21 21 21 21 12
0111 05 12 0111 0111 0111 0111 0111 0111 0111 0111 03 03 03 03 21
11 21 11 11 02 02 02 11 11 11 11 02 02 02 02 0111
04 0111 12 03 0111 03 0111 0111 0111 0111 0111 03 03 03 03 11
21 0111 03 03 03 03 03 11 11 11 11 02 02 02 02
"""),
    (29, 25, False, F(3024629,31680), """
51 41 41 32 51 41 41 22 22 41 41 31 22 41 41 13
13 41 12 12 13 41 41 1121 12 21 12 31 1121 21 12 05
05 03 41 05 05 03 31 21 21 03 21 21 21 03 21 0111
03 03 12 11 0111 02 03 02 02 21 21 02 02 11 02
"""),
    (29, 28, True, F(19753909,158400), """
51 42 51 32 32 32 32 22 22 22 22 2131 2131 31 31 14
51 41 41 12 12 13 13 22 22 41 41 12 12 41 41 13
14 41 41 31 31 13 13 12 12 12 12 12 12 12 12 05
05 05 05 05 05 05 05 0121 0121 0121 0121 04 04 21 21 04
04 03 03 0111 0111 03 03 21 11 03 0111 11 11 02 02 0111
04 03 03 0111 0111 03 03 11 11 11 11 11 11 02 02
"""),
]


def verify(p, k, expand, expected, code):
    path = tuple(PLANS[23])
    helpers = tuple(sorted(({13,23} | set(EXTRA)) - set(path[:path.index(p)+1])
                           - set(PLANS[23][p])))
    old = F(bank(CORE+helpers)[k], SCALE)
    axes = CORE[1:]+tuple(x for x in helpers if x <= 31)
    assert axes == (3,5,7,11,13,23)+((29,) if p == 31 else ())
    assert k in (p-1, p-1-len(PLANS[23][p]))
    widths = [(1,5,4) if expand and r == 5 else (1,r-1) for r in axes]
    states = list(product(*(range(len(w)) for w in widths)))
    need = Counter({states[0]:k})
    for s, word in zip(states[1:], code.split(), strict=True):
        if word == "-":
            continue
        for i,n in zip(map(int,word[::2]), map(int,word[1::2]), strict=True):
            assert s[i] and n
            need[s] += n*widths[i][s[i]]
            target = list(s)
            target[i] -= 1
            need[tuple(target)] -= n
    total = mass = F()
    for s in states:
        w = prod(prod(a[:j+1]) for j,a in zip(s,widths))
        free = [r for r,j in zip(axes,s) if r in DEPTHS and not j]
        choices = sorted(b*prod(factors) for b in (1,1,2,4)
                         for factors in product(*[(1,r) for r in free]))
        assert 0 <= need[s] <= len(choices)
        mass += F(need[s],w)
        total += F(sum(choices[:need[s]]),w)
    print(p, k, old, total, expected, float(old-total))
    assert mass == k and total == expected < old
    return (old-total)/(4620*23*p*(p-1 if k == p-1 else 1))


if __name__ == "__main__":
    bank = bank_solver(DEPTHS,CORE,66,True)
    assert len(TABLES) == 4
    assert {(p,k) for p,k,*_ in TABLES} == {(31,26),(31,30),(29,25),(29,28)}
    delta = sum(verify(*row) for row in TABLES)
    assert delta == F(4641906911,2118423162240000)
    assert BASE-delta < F(1030942574376,10**12)
    print(delta, float(delta), BASE-delta, float(BASE-delta))
    start_cost, end_cost = BASE,BASE-delta
