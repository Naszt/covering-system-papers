"""Coordinate 7-adic ancestors with the 19,29 branch below 11. No solver or floating-point comparison."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from verify_density_six_descendants import SCALE, bank_solver
from verify_density_six_seven_ancestors import oracle
from verify_density_six_mixed import CORE
from verify_density_six_branch_cost import construct
from verify_density_six_levels import U, Axis, ROOT

BASE = F(
    165800667519346098567576029500682875504089009044810529078670075833142547510432252085343,
    160825608656913473526692918163305071308744596852485734704782028383305062657556480000000)

# Keyed by odd axes, demand and restriction. Each nonzero state gives axis-count pairs.
TABLES = {
    ((3, 5, 7, 11, 13, 17, 19, 23), 25, 'normal'): ((), F(344433193,3041280), """
71 61 61 51 51 51 51 42 71 61 61 51 51 51 51 32
32 61 61 51 51 51 51 32 32 61 61 51 51 51 51 22
22 21 21 21 21 21 21 22 22 21 21 21 21 21 - 22
22 21 21 21 21 21 21 22 22 21 21 21 21 21 21 12
12 12 12 12 12 12 12 12 12 12 12 12 12 12 12 12
12 12 12 12 12 12 12 12 12 12 12 12 12 12 12 11
11 21 21 21 21 21 21 11 11 21 21 21 21 21 21 11
11 21 21 21 21 21 21 11 11 21 21 21 21 21 21 05
05 05 05 05 05 05 05 05 05 05 05 05 05 05 05 05
05 05 05 05 05 05 05 05 05 05 05 05 05 05 05 04
04 21 21 21 21 21 21 04 04 21 21 21 21 21 21 04
04 21 21 21 21 21 21 04 04 21 21 21 21 21 02 0111
0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111
0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 0111 11
11 02 02 02 02 02 02 11 11 02 02 02 02 02 02 11
11 02 02 02 02 02 02 11 11 02 02 02 02 02 02
"""),
    ((3, 5, 7, 11, 13, 17, 19, 23), 28, 'normal'): ((5,), F(2217959197,15206400), """
71 61 61 51 51 51 61 42 71 61 61 51 51 61 51 32
71 61 61 51 51 51 51 41 41 41 31 51 51 51 61 22
22 21 22 21 22 21 22 22 22 22 22 21 41 22 41 22
22 22 31 22 31 22 22 22 22 22 41 22 41 22 22 13
12 61 - 51 12 51 61 13 13 61 13 51 51 51 51 31
12 31 12 31 12 31 31 31 41 31 31 31 31 31 11 11
11 21 11 21 11 21 21 11 11 11 11 21 11 11 11 11
11 11 11 11 11 11 11 11 11 11 11 11 11 11 11 13
11 13 - 13 13 13 13 41 13 13 13 13 13 13 13 31
12 31 12 12 31 12 31 31 12 12 12 12 12 31 31 11
11 21 11 21 11 21 21 11 11 11 11 21 11 11 11 11
11 11 11 11 11 11 11 11 11 11 11 11 11 11 11 05
05 05 05 05 04 05 05 05 05 05 41 05 05 05 05 05
05 05 06 05 05 05 05 31 31 31 31 05 05 05 05 04
04 21 04 21 03 21 04 04 04 04 04 21 04 04 04 04
04 04 0121 04 0121 04 04 04 04 04 04 04 04 04 04 0111
0111 04 11 03 11 03 04 03 03 03 0111 03 03 03 04 03
0111 03 0111 0111 03 0111 03 03 04 0111 0111 0111 0111 03 11 11
11 02 11 02 11 02 02 11 11 11 11 02 11 11 11 11
11 11 11 11 11 11 11 11 11 11 11 11 11 11 11 0111
11 0111 11 03 03 03 0111 03 03 03 03 03 03 03 0111 03
0111 03 0111 0111 03 0111 03 03 0111 0111 0111 0111 0111 03 03 11
11 02 11 02 11 02 02 11 11 11 11 02 11 11 11 11
11 11 11 11 11 11 11 11 11 11 11 11 11 11 11
"""),
    ((3, 5, 7, 13, 17, 23), 28, 'normal'): ((5,), F(3730007,28160), """
51 41 41 32 32 41 41 23 22 41 41 23 22 41 41 13
51 41 41 12 1131 31 41 12 22 12 12 12 31 12 22 13
13 13 13 31 13 41 41 12 1121 12 12 12 12 1121 12 05
05 04 04 05 06 04 04 04 21 04 04 04 21 03 03 0111
04 03 03 0111 0211 03 03 11 02 11 11 11 02 02 02 0111
0111 03 03 0111 12 04 04 11 02 11 11 11 02 02 02
"""),
    ((3, 5, 7, 13, 17, 19, 23), 28, 'normal'): ((), F(55520231,456192), """
61 51 51 41 41 51 51 32 61 51 51 41 41 51 31 23
61 51 51 41 41 51 41 2131 31 31 31 41 31 31 31 13
13 13 13 41 41 13 51 13 13 51 13 31 31 41 31 1121
12 12 12 1121 1121 12 1121 12 12 1121 1121 12 12 1121 21 05
05 04 04 04 04 04 05 05 05 05 04 04 05 05 31 03
04 04 04 03 03 04 03 04 0121 21 03 04 0121 21 0121 0111
0111 03 03 03 03 03 04 0111 03 04 02 03 03 04 0111 02
11 11 11 02 02 11 02 11 11 02 02 11 11 02 11
"""),
    ((3, 5, 7, 17, 19, 23), 28, 'normal'): ((3,5), F(8765917,63360), """
51 41 51 31 31 31 31 23 22 41 22 31 31 31 31 13
51 13 41 13 31 31 31 12 22 12 12 12 12 12 12 13
13 13 13 13 13 13 12 12 12 12 12 12 12 12 12 06
05 41 06 31 04 31 03 03 02 04 22 03 03 03 03 12
04 12 0211 0211 03 0211 04 11 02 11 11 11 11 11 11 0211
0111 0211 02 0211 0211 0111 12 11 11 11 11 11 11 11 11 05
05 05 05 05 05 05 05 0121 21 04 04 0121 0121 0121 0121 03
04 03 04 03 03 04 04 11 02 11 11 11 11 11 11 03
0111 03 0111 03 03 0111 0111 11 11 11 11 11 11 11 11
"""),
    ((3, 5, 7, 17, 19), 28, 'normal'): ((3,5), F(859879,5760), """
41 31 31 23 41 31 31 13 13 13 12 12 12 12 12 13
13 13 31 12 12 12 21 06 41 31 31 03 04 03 03 0111
0112 0211 12 11 11 11 02 0111 12 0111 04 11 11 11 21 06
05 05 05 0121 04 0121 03 0111 04 04 03 11 11 11 02 0111
0111 0111 04 11 11 11 02
"""),
    ((3, 5, 7, 19, 23), 28, 'normal'): ((3,5), F(663397,4752), """
41 31 41 23 22 22 22 14 41 31 41 12 22 22 22 14
14 13 14 1121 22 12 22 05 05 31 05 03 21 22 21 03
04 12 04 11 02 11 02 03 0111 12 0111 11 02 11 02 05
05 05 05 0121 21 04 21 03 04 0111 04 11 02 11 02 03
0111 0111 0111 11 02 11 02
"""),
    ((3, 5, 7, 19, 23), 29, 'normal'): ((3,5), F(7204217,47520), """
41 31 41 23 22 22 22 14 41 31 41 12 22 22 22 14
14 13 14 1121 22 12 12 05 05 31 05 03 21 22 21 03
04 12 04 11 02 11 21 03 0111 12 03 11 02 11 21 05
05 05 05 0121 21 04 21 03 04 0111 04 11 02 11 02 03
0111 0111 0111 11 02 11 02
"""),
    ((3, 5, 7, 19, 23), 28, 'restricted'): ((3,5), F(238831,1440), """
41 31 31 23 41 31 31 13 41 13 41 1121 12 12 22 13
14 31 14 1121 22 22 12 05 05 31 05 22 04 22 04 11
04 02 03 11 11 11 11 11 0111 02 04 11 02 11 11 04
05 06 05 04 04 04 04 11 04 12 03 11 01 11 11 11
0111 12 04 11 02 11 11
"""),
    ((3, 5, 7, 19, 23, 29), 30, 'restricted'): ((5,), F(62980481,332640), """
51 41 41 32 51 41 41 24 24 41 41 23 31 41 41 13
13 41 41 15 14 41 51 13 12 12 1221 22 22 13 22 13
13 14 14 14 13 14 15 1221 22 22 13 1121 12 1221 22 04
04 05 05 06 06 05 05 04 04 04 04 0121 0121 04 04 11
11 04 04 04 04 04 04 02 11 11 02 11 11 02 02 11
11 0111 0111 0111 0211 0111 0211 02 11 11 02 11 11 02 02
"""),
}


def cost(axes, depths, k, mode='normal'):
    expand, expected, code = TABLES[axes, k, mode]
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
        choices = []
        for ex in product(*free):
            if 11 in axes:
                if ex[3] and (s[0] or s[2] or ex[2]):
                    continue
            else:
                y = depths[7]-ex[2]
                if y < 1 or (y == 1 and (depths[7] == 3 or ex[0] == depths[3])):
                    continue
                if y == 1 and mode == 'restricted' and (not (s[3] or s[4])):
                    continue
            a = prod(p**e for p,e in zip(axes,ex))
            choices.extend([a,a,2*a,4*a])
        choices.sort()
        assert 0 <= need[s] <= len(choices)
        if 11 in axes and k == 25 and sum(s) == 1:
            if s[0]:
                assert 10 in choices[:need[s]]
            if s[1]:
                assert choices[need[s]-1] == 11 and 14 in choices
                choices[need[s]-1] = 14
        mass += F(need[s], w)
        total += F(sum(choices[:need[s]]), w)
    assert mass == k and total == expected
    return total


def check31():
    # Only the untouched 19,31 branch can have matching large primes.
    h = (13,17,19,23,29)
    batch = construct(U | {11: Axis((7,))}, (), 26, core=CORE+h)
    for family in batch:
        for a in family:
            if a[11] == ROOT and a[13] == a[17] == ROOT:
                assert a[7].depths() == (1,1)
                if a[3] != ROOT:
                    assert {p for p in h if a[p] != ROOT} == {29}
    v, tags = oracle(CORE, {2:2,5:1,7:1,11:1})(h,30)
    assert v == F(872969257,5322240)
    for tag in tags:
        if not tag.primes & {13,17}:
            assert tag.y == 1
            if tag.z == 1:
                assert tag.primes <= {29}


def savings():
    check31()
    d = {2:2,5:1,7:1,11:1}
    h = (3,5,7,11,13,17,19,23)
    prior = bank_solver(d,CORE,66,True)((2,)+h)
    assert F(prior[25],SCALE) == F(1744991,15360)
    assert F(prior[28],SCALE) == F(2251871,430080)*28
    gains = [(F(prior[k],SCALE)-cost(h,d,k))/(1540*19*29*w)
             for k,w in [(25,1),(28,28)]]
    for q,p,aux in [(13,17,(13,17,23)), (13,19,(13,17,19,23)),
                    (17,23,(17,19,23)), (17,19,(17,19))]:
        d = {2:2,3:1,5:1,7:2 if q == 13 else 3}
        den = 2940 if q == 13 else 20580
        axes = (3,5,7)+aux
        old = bank_solver(d,(2,3,5,7),66,True)((2,)+axes)
        gains.append((F(old[28],SCALE)-cost(axes,d,28))/(den*q*p*28))

    d = {2:2,3:3,5:1,7:2}
    axes = (3,5,7,19,23)
    old = bank_solver(d,(2,3,5,7),66,True)((2,)+axes)
    shifted = bank_solver(d | {7:0},(2,3,5,7),66,True)
    # The 29 arrow repeats the same 28 inputs at every depth.
    before = F(old[28],SCALE)+F(shifted((2,)+axes)[28],28*SCALE)
    after = cost(axes,d,28)*F(29,28)
    gains.append((before-after)/(26460*19*29))
    # Under 31: 29 direct inputs, a single 29-arrow, a recursive 31-arrow.
    before = (F(old[29],SCALE)+F(shifted((2,)+axes)[28],28*SCALE)
              + F(shifted((2,)+axes+(29,))[30],30*SCALE))
    after = (cost(axes,d,29)+cost(axes,d,28,'restricted')/28
             + cost(axes+(29,),d,30,'restricted')/30)
    gains.append((before-after)/(26460*19*31))
    assert len(TABLES) == 10 and all(g > 0 for g in gains)
    for g in gains:
        print(g, float(g))
    return sum(gains)


if __name__ == "__main__":
    gain = savings()
    assert gain == F(35536287034509281,25105978601512833024000)
    assert BASE-gain < F(1030933078776,10**12)
    print(gain, float(gain), BASE-gain, float(BASE-gain))
    start_cost, end_cost = BASE,BASE-gain
