"""Check the 29-child under 17 and subtract the lost quinary saving."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from verify_density_six_second_level import ROWS, PLANS, heads

from verify_density_six_child_carries import BASE, PLATES as OLD, verify as previous
from verify_density_six_seven_ancestors import tail
from verify_density_six_second_level import price, CORE, PRIMES

# Nonzero states in lexicographic order. Each pair is (axis index, group count).
PLATES = [
    (0, 24, False, F(18558409,168960), """
61 51 61 42 61 51 61 31 31 31 31 31 31 31 31 22
22 21 22 22 22 21 22 21 21 21 21 21 21 21 21 12
13 12 12 13 13 12 13 31 31 31 31 31 31 12 31 11
11 21 11 11 11 21 11 21 21 21 21 21 21 21 21 06
05 51 06 05 05 41 05 31 31 31 31 31 31 31 31 04
04 21 04 04 04 21 04 21 21 21 21 21 21 21 21 0111
04 12 0111 03 03 0111 03 03 03 03 03 03 03 0111 03 11
11 02 11 11 11 02 11 02 02 02 02 02 02 02 02
"""),
    (0, 28, False, F(8680647,56320), """
61 51 61 42 61 51 61 32 61 51 51 31 41 41 31 22
22 22 22 22 22 21 22 22 22 22 22 21 21 21 22 13
12 12 13 13 13 13 13 12 12 12 31 31 12 31 31 11
11 11 11 11 11 21 11 11 11 11 11 21 21 21 11 06
07 51 06 05 05 41 05 05 06 0131 05 31 41 41 31 04
04 04 04 04 04 21 04 04 04 04 04 21 21 21 04 04
12 12 0211 03 03 0111 03 0111 0111 0111 03 03 0111 03 03 11
11 11 11 11 11 02 11 11 11 11 11 02 02 02 11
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
                if 11 in factors and (s[2] or 7 in factors or (s[0] and s[4])):
                    continue
                choices.append(binary*prod(factors))
        assert 0 <= req[s] <= len(choices)
        selected = sorted(choices)[:req[s]]
        assert axes == (3,5,7,11,13,17,23)
        if k == 24 and s == (1,0,0,0,0,0,0):
            assert 10 in selected
        # A discarded 11 prefix costs at least 11. The allowed such
        # terms have v7=1 and either v3=0 or no factor 13.
        if any(v >= 11 for v in selected):
            assert max(selected) <= 20
        mass += F(req[s],w)
        cost += F(sum(selected),w)
    assert mass == k and cost == expected
    gain = (h-cost/(p-1) if k == p-1 else subtotal-cost)/(1540*q*p)
    print(q,p,k,cost,gain,float(gain))
    assert gain > 0
    return gain


def main():
    # Of the tail rows only the first two can contain 17,29.
    # Later changes to the tail never use 29 in the replacement leaves.
    rows = [
        (13,2,0,(17,19,23,29),{19:(29,23),17:(29,23)},{(13,17,23)}),
        (17,3,0,(19,23,29),{23:(29,),19:(29,)},set()),
    ]
    for args in rows:
        _, labels, _ = tail(*args)
        for tag in labels:
            if {17,29} <= tag.primes <= {13,17,23,29} and tag.y == 1:
                assert 13 in tag.primes and tag.z == 1
    start = BASE-sum(previous(*entry) for entry in OLD)
    v = price({2:2, 5:2, 7:1, 11:1}, CORE+(17,29), 47,
              (13,23)+tuple(p for p in PRIMES if p > 47))
    assert v*10**9//1 == 10842985509
    delta = sum(verify(*row) for row in PLATES)-(14-v)/(1540*17*29*5)
    total = start-delta
    print("gain",delta,float(delta),"total",total,float(total))
    assert total < F(1030944766,10**9)
    return start,total


if __name__ == "__main__":
    start_cost, end_cost = main()
