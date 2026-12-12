"""Conditional hinge estimates after sieving supports of linear and quadratic primes."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb

from verify_four_degree_bounds import SCALE, histogram_block, power_up, primes, up
from verify_f3_sparse_spectrum import GAP

S = 10**8


@cache
def support(i, j):
    # Exact support with i linear and j quadratic axes, positive exponents.
    degrees = [1]*i+[2]*j
    small = sum(F(1, 3**d) for a in product(*(range(e, 4, e) for e in degrees))
                if (d := sum(a)) < 4)
    return F(1, 2**i*8**j)-small


@cache
def H(i, j):
    if i+j == 0:
        return F(1)
    x, y = (1, 0) if i else (0, 1)
    a, b = i-x, j-y
    result = H(a, b)-sum(
        comb(a, r)*comb(b, t)*support(r+x, t+y)*H(a-r, b-t)
        for r in range(a+1) for t in range(b+1))
    assert result > 0
    return result


@cache
def start(limit, a=3, b=3):
    raw = {(0, 0, 1): SCALE}
    for e in [1, 2]:
        N = 3**e
        raw, _ = histogram_block(raw, limit, (a if e == 1 else b), N, e, F(1, N), {})
    hist = defaultdict(int)
    for (r, t, d), v in raw.items():
        hist[0, 0, d] += ceil(H(a-r, b-t)*v)
    mass = mean = third = F(0)
    for r, t in product(range(a+1), range(b+1)):
        w = H(a-r, b-t)*comb(a, r)*comb(b, t)*F(2**(a-r)*8**(b-t), 3**a*9**b)
        first = cube = F(1)
        for N, count in [(3, r), (9, t)]:
            first *= (1+F(N, N-1))**count
            cube *= (1+F(N*(7*N*N-2*N+1), (N-1)**3))**count
        mass += w
        mean += first*w
        third += cube*w
    return hist, mass, mean, third


def check(schedule, full, a=3, b=3):
    limit = max(t for e, m, t in schedule)
    hist, mass, mean, third = start(limit, a, b)
    charges = {}
    for e, m, t in schedule:
        N = 3**e
        assert 0 < t < N-1 and e >= 3
        # For a cubic axis the pure first power is inadmissible.
        shift = F(26, 27) if e == 3 else 0
        w = F(N-1)/(N-1-t+shift)
        third = up(third*power_up(1+w*F(7*N*N-2*N+1, (N-1)**3), m))
        for i in range(0, m, 256):
            size = min(m-i, 256)
            growth = (1+w/(N-1))**size
            hist, correction = histogram_block(
                hist, limit, size, N, e, w/N, {(0, 0): SCALE*t})
            hinge = mean*(growth-1)*(N-1)/w - size*t*mass + correction
            assert hinge >= 0
            charges[e] = up(charges.get(e, 0)+hinge*w/(N-1))
            mean = up(mean*growth)
    if full:
        for e in range(10, 21):
            N = 3**e
            u = F(3, 2)*F(7*N*N-2*N+1, (N-1)**3)
            growth = power_up(1+u, primes(3, e))
            charges[20] = up(charges.get(20, 0)+2*third*(growth-1)/(u*(N-1)**3))
            third = up(third*growth)
        charges[21] = 3*third*F(21**10, 20**11*9**21)/(1-F(22, 21)**10/9)
    return sum(ceil(x*S) for x in charges.values())


def grid():
    for a, b, limits in [
        (1, 3, [(8, 18)]), (2, 2, [(8, 18)]),
        (2, 3, [(6, 18), (7, 16), (8, 12)]),
        (3, 0, [(7, 18), (8, 14)]),
        (3, 1, [(3, 18), (4, 17), (5, 12), (6, 7), (7, 2)]),
        (3, 2, [(0, 18), (1, 14), (2, 9), (3, 4)]),
    ]:
        for c, d in limits:
            schedule = [(3, c, 8), (4, d, 24)]
            schedule += [(e, primes(3, e), t)
                         for e, t in enumerate((72, 256, 768, 2048, 5184), 5)]
            value = check(schedule, True, a, b)
            print(a, b, c, d, value, int(H(a, b)*S), flush=True)
            assert value < H(a, b)*S


def verify():
    grid()
    assert all(H(i, j) > 0 for i, j in product(range(4), repeat=2))
    assert H(3, 3) == GAP
    for a, b in enumerate([34, 28, 21, 14, 6]):
        rows = [(4, (a+1)//2, 36), (4, a//2, 40), (5, b, 96)]
        rows += [(e, primes(3, e), t) for e, t in enumerate((288, 768, 2304, 6144), 6)]
        value = check(rows, True)
        print("full", a, b, value, flush=True)
        assert value < S*GAP
    for a, b in enumerate([48, 46, 40, 32, 24, 14, 0]):
        x, y, z = [(36, 40, 96), (36, 40, 96), (36, 40, 96),
                   (40, 40, 108), (40, 48, 120), (40, 48, 128), (40, 48, 144)][a]
        rows = [(4, (a+1)//2, x), (4, a//2, y), (5, b//2, z), (5, b-b//2, 144)]
        value = check(rows, False)
        print("limited", a, b, value, flush=True)
        assert value < S*GAP


if __name__ == "__main__":
    verify()
