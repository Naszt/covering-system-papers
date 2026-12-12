"""A finite necessary configuration for a distinct degree-four cover of F_3[x]."""
from fractions import Fraction as F
from math import ceil

from verify_four_degree_bounds import low_increment, power_up, primes, up
from verify_f3_sparse_spectrum import evaluate, GAP, low_spectrum_gap


def third_tail(spec, cutoff):
    moment = F(1)
    for e, m, omega in spec:
        N = 3**e
        u = omega*F(7*N*N-2*N+1, (N-1)**3)
        moment = up(moment*power_up(1+u, m))
    cost = F(0)
    for e in range(cutoff+1, 21):
        N = 3**e
        u = F(3, 2)*F(7*N*N-2*N+1, (N-1)**3)
        growth = power_up(1+u, primes(3, e))
        cost = up(cost+2*moment*(growth-1)/(u*(N-1)**3))
        moment = up(moment*growth)
    return cost+3*moment*F(21**10, 20**11*9**21)/(1-F(22, 21)**10/9)


def product_bound(spec, degree):
    total = F(1)
    coeff = [F(1)]+[F(0)]*degree
    for e, m, omega in spec:
        total = up(total*power_up(1+omega/(3**e-1), m))
        coeff = low_increment(coeff, e, 3**e, m, omega)
    return total, coeff


def verify():
    low_spectrum_gap()
    k, cutoff = 6, 13
    schedule = [(3, 8, 1), (4, 18, 4), (5, 48, 16)]
    schedule += [(e, primes(3, e), (3**e-1)//(3*k)) for e in range(6, 10)]
    charges = evaluate(schedule, 9, k, ())
    bound = F(sum(charges.values()), 10**7)
    print("conditional sixfold bound", charges, bound)
    assert bound == F(8571516, 10**7)

    low = [(1, 3, F(1)), (2, 3, F(1))]
    high = [(e, m, F(3**e-1, 3**e-1-k*t)) for e, m, t in schedule]
    high += [(e, primes(3, e), F(3, 2)) for e in range(10, cutoff+1)]
    tail = third_tail(low+high, cutoff)

    for L, K, excess, floor in [(15, 85, 0, 2492), (20, 100, 2, 10338)]:
        low_total, p = product_bound(low, L)
        high_total, q = product_bound(high, K)
        # Avoid subtracting a rounded upper bound. Coefficients are exact.
        large_low = (low_total-sum(p))*(high_total-1)
        large_total = sum(p[j]*(high_total-sum(q[:K-j+1])) for j in range(L+1))
        outside = [ceil(v*10**7) for v in (large_low, large_total, tail)]
        single = max(w/3**e for e, m, w in high)
        assert single == F(26, 20*27)
        margin = 1-bound-excess*single
        assert margin > 0
        mass = GAP-F(sum(outside), 10**7)/margin
        print("window", L, K, "outside", outside, "mass > ", int(mass*10**6), "/ 10^6")
        assert mass > F(floor, 10**6)


if __name__ == "__main__":
    verify()
