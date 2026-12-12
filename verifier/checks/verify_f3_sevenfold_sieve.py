"""Sevenfold obstruction on irreducibles of degree at least three.

All probabilities use rational numbers or upper integer rounding.
The cube prefix is sieved before taking the positive part on later axes.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, comb

from verify_four_degree_bounds import SCALE, histogram_block, power_up, primes, up
from verify_f3_finite_window import product_bound, third_tail
from verify_f3_sparse_spectrum import GAP, low_spectrum_gap

K = 7
THRESHOLDS = (4, 12, 32, 128, 360, 1024, 2304)
S = 10**8
LOW = [(1, 3, F(1)), (2, 3, F(1))]


def survival(k=K):
    H = [F(1)]
    for n in range(1, 9):
        H.append(H[-1] - sum(
            comb(n-1, s-1)*F(k, (26-k)**s)*H[n-s] for s in range(2, n+1)))
    assert min(H) > 0
    return H


def start(H, k=K):
    N, w = 27, F(26, 26-k)
    p = w/N
    # Use the first histogram counter to track occupied cubic axes.
    raw, _ = histogram_block({(0, 0, 1): SCALE}, max(THRESHOLDS), 8,
                             N, 1, p, {})
    hist = defaultdict(int)
    for (r, _, d), weight in raw.items():
        hist[0, 0, d] += ceil(H[8-r]*weight)
    mass = mean = third = F(0)
    for r in range(9):
        weight = H[8-r]*comb(8, r)*p**r*(1-p)**(8-r)
        mass += weight
        mean += weight*(1+F(N, N-1))**r
        third += weight*(1+F(N*(7*N*N-2*N+1), (N-1)**3))**r
    return hist, mass, mean, third


def schedule(cutoff, k=K):
    spec = [(3, 8, F(26, 26-k))]
    for e in range(4, cutoff+1):
        N = 3**e
        w = F(N-1, N-1-k*THRESHOLDS[e-4]) if e <= 10 else F(3, 2)
        assert 1 <= w < N
        spec.append((e, primes(3, e), w))
    return spec


def charge(H, k=K):
    hist, mass, mean, third = start(H, k)
    costs = []
    for (e, m, w), h in zip(schedule(10, k)[1:], THRESHOLDS, strict=True):
        N = 3**e
        third = up(third*power_up(1+w*F(7*N*N-2*N+1, (N-1)**3), m))
        cost = F(0)
        for i in range(0, m, 256):
            size = min(m-i, 256)
            growth = (1+w/(N-1))**size
            hist, correction = histogram_block(
                hist, max(THRESHOLDS), size, N, e, w/N, {(0, 0): SCALE*h})
            hinge = mean*(growth-1)*(N-1)/w - size*h*mass + correction
            assert hinge >= 0
            cost = up(cost+k*hinge/(N-1-k*h))
            mean = up(mean*growth)
        costs.append(ceil(cost*S))
    high = F(0)
    for e in range(11, 21):
        N = 3**e
        u = F(3, 2)*F(7*N*N-2*N+1, (N-1)**3)
        growth = power_up(1+u, primes(3, e))
        high = up(high+2*k**3*third*(growth-1)/(u*(N-1)**3))
        third = up(third*growth)
    N = 3**21
    assert 3*(7+F(1, N*N)) <= 22*(1-F(1, N))**3
    assert 2*F(N, N-1)**3 < 3
    tail = 3*k**3*third*F(21**10, 20**11*9**21)/(1-F(22, 21)**10/9)
    return costs + [ceil(high*S), ceil(tail*S)]


def outside(cutoff, L, T):
    spec = schedule(cutoff)
    full = third_tail(LOW+spec, cutoff)
    P, p = product_bound(LOW, L)
    Q, q = product_bound(spec, T)
    large_low = (P-sum(p))*(Q-1)
    large_total = sum(p[j]*(Q-sum(q[:T-j+1])) for j in range(L+1))
    return [ceil(v*S) for v in (large_low, large_total, full)]


def verify():
    low_spectrum_gap()
    H = survival()
    costs = charge(H)
    assert H[8] == F(8209945076, 16983563041)
    margin = H[8]-F(sum(costs), S)
    print("cubic survival", H[8], "charges x 10^8", costs, "sum", sum(costs))
    assert sum(costs) == 46440703 and margin > F(1899831, S)
    # With eight classes per modulus the very same thresholds fail.
    H8 = survival(8)
    trial = sum(charge(H8, 8))
    assert H8[8] == F(506365367, 1377495072)
    print("eightfold trial x 10^8", trial)
    assert trial == 68874075 and F(trial, S) > H8[8]

    for cutoff, L, T, floor in [(14, 18, 104, 887), (15, 20, 120, 21331)]:
        charges = outside(cutoff, L, T)
        mass = GAP-F(sum(charges), S)/margin
        print("window", cutoff, L, T, "outside x 10^8", charges,
              "mass >", int(mass*10**6), "/ 10^6")
        assert mass > F(floor, 10**6)


if __name__ == "__main__":
    verify()
