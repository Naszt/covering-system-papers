"""Check the regrouping beneath the first 17 and 19 branches by exact counts."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from verify_density_six_second_level import ROWS, PLANS, heads

BASE = F(
    165803121196537156170999279151783684052244053373260545912245697362780095992161022036903,
    160825608656913473526692918163305071308744596852485734704782028383305062657556480000000)
# Nonzero states in lexicographic order. Each pair is (axis index, group count).
PLATES = [
    (1, 19, True, F(527947,7680), """
51 41 41 31 31 41 41 21 21 21 21 21 21 21 21 12
12 41 41 11 11 31 31 21 21 21 21 21 21 21 21 12
12 12 12 31 31 12 12 21 21 21 21 21 21 21 21 05
04 04 04 31 31 04 04 21 21 21 21 21 21 21 21 02
02 02 03 11 11 02 02 02 02 02 02 02 02 02 02 02
02 02 02 03 03 02 03 02 02 02 02 02 02 02 02
"""),
    (1, 22, True, F(48645,512), """
51 41 51 32 51 41 51 21 21 21 21 22 21 22 21 12
12 12 12 12 12 41 12 21 21 21 21 11 21 11 21 12
12 12 12 12 12 12 12 21 21 21 21 11 21 11 21 06
05 41 05 05 05 31 05 21 21 21 21 04 21 04 21 0111
0111 0111 0111 0111 0111 04 0111 02 02 02 02 11 02 11 02 0111
0111 0111 0111 0111 0111 0111 0111 02 02 02 02 11 02 11 02
"""),
    (4, 20, True, F(9977237,138240), """
61 51 61 41 41 51 41 31 31 51 31 41 41 41 31 21
21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 12
12 12 12 41 41 12 41 11 11 12 11 31 31 31 31 21
21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 12
12 12 12 12 12 12 12 31 31 12 31 12 12 31 12 21
21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 05
05 04 05 04 04 05 04 31 31 04 31 04 04 04 03 21
21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 02
11 0111 11 03 02 0111 03 11 11 02 11 02 02 03 02 02
02 02 02 02 02 02 02 02 02 02 02 02 02 02 02 02
0111 0111 0111 03 03 0111 0111 03 03 03 03 03 02 03 02 02
02 02 02 02 02 02 02 02 02 02 02 02 02 02 02
"""),
    (4, 22, True, F(60893833,691200), """
61 51 61 41 41 51 61 32 61 51 51 41 61 41 51 22
22 21 22 21 41 22 22 21 22 21 22 21 31 21 31 12
12 51 12 12 41 41 12 12 11 31 31 12 12 12 12 11
11 21 11 21 11 11 11 21 11 21 11 21 21 21 21 12
12 13 12 12 13 12 41 31 31 31 12 12 31 31 31 11
11 21 11 21 21 11 21 21 11 21 11 21 21 21 21 05
05 05 05 41 04 05 05 05 05 05 05 31 05 31 04 04
04 21 04 21 03 04 03 21 04 21 04 21 03 21 03 0111
0111 03 0111 0111 03 04 03 03 11 03 0111 0111 03 03 03 11
11 02 11 02 02 11 02 02 11 02 11 02 02 02 02 0111
0111 03 0111 0111 03 0111 03 03 03 03 02 0111 03 03 03 11
11 02 11 02 02 11 02 02 11 02 11 02 02 02 02
"""),
]


def verify(index, k, expand, expected, code):
    q, p, subtotal, _, _, h = ROWS[index]
    aux = next(a for _, _, _, x, a, _, _ in heads() if x == q)
    used = tuple(PLANS[q])
    remaining = (set(aux) | {q}) - set(used[:used.index(p)+1]) - set(PLANS[q][p])
    axes = (3,5,7,11)+tuple(sorted(r for r in remaining if r <= 31))
    assert k in (p-1, p-1-len(PLANS[q][p]))
    widths = [(1,5,4) if expand and r == 5 else (1,r-1) for r in axes]
    states = list(product(*(range(len(w)) for w in widths)))
    req = Counter({states[0]: k})
    for state, text in zip(states[1:], code.split(), strict=True):
        if text == "-":
            continue
        assert len(text) % 2 == 0
        for i,n in zip(map(int,text[::2]), map(int,text[1::2]), strict=True):
            assert state[i] and n
            req[state] += n*widths[i][state[i]]
            other = list(state)
            other[i] -= 1
            req[tuple(other)] -= n
    mass = cost = F()
    for s in states:
        w = prod(prod(a[:j+1]) for a,j in zip(widths,s))
        free = [r for r,j in zip(axes,s) if r in (5,7,11) and not j]
        choices = []
        for factors in product(*[(1,r) for r in free]):
            for binary in (1,1,2,4):
                if 11 in factors:
                    continue
                choices.append(binary*prod(factors))
        assert 0 <= req[s] <= len(choices)
        selected = sorted(choices)[:req[s]]
        if p == 23 and k != 22 and s == (1,)+(0,)*(len(s)-1):
            assert selected.count(7) == 2 and req[s] >= 4
        mass += F(req[s],w)
        cost += F(sum(selected),w)
    assert mass == k and cost == expected
    gain = (h-cost/(p-1) if k == p-1 else subtotal-cost)/(1540*q*p)
    print(q,p,k,cost,gain,float(gain))
    assert gain > 0
    return gain


def main():
    assert len({(i,k) for i,k,*_ in PLATES}) == len(PLATES)
    delta = sum(verify(*row) for row in PLATES)
    assert delta == F(14259281,3953892096000)
    assert BASE-delta < F(1030946145,10**9)
    print("gain",delta,float(delta),"total",BASE-delta,float(BASE-delta))
    return BASE,BASE-delta


if __name__ == "__main__":
    start_cost, end_cost = main()
