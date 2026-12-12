"""Outward bounds for all prime powers q >= 13. Run with assertions enabled."""
from fractions import Fraction as Q
from math import comb

from verify_q11_linear_degree_split import Interval, SCALE, power_sum


def exp_upper(x):
    term = total = Q(1)
    for j in range(1, 37):
        term *= x / j
        total += term
    assert 0 < x < 37
    return total + term * x / (37 - x)


def large_fields():
    delta = Q(189, 1000)
    c = 3 / (1 - delta)
    prefix = Q(1)
    total = Q(0)
    for d in range(1, 10):
        growth = exp_upper(c / d)
        block = prefix * (growth - 1) / (4 * delta * (3 * 23**d - 1))
        total += block
        prefix *= growth
    assert growth / 23 < Q(1, 14)
    total += block / 13
    assert total < Q("0.973")
    print("q >= 23:", (total * 10**9).__ceil__(), "/ 10^9")


def linear_pairs(q, x, limit):
    assert Q(1, (q-2)**2) <= x * (1-x)**(2*q-4)
    def coefficient(s):
        neighbours = comb(q, 2) - comb(q-s, 2)
        return comb(q, s) / (1-x)**neighbours

    mass = Interval.of(sum(coefficient(s) / (q-2)**s for s in range(3, q+1)))
    atom = Q(3*q-1, (q-1)*(q-2))
    moment = Interval.of(sum(coefficient(s) * atom**s for s in range(q+1)))
    counts = {1: q}
    delta = Q(3, 10)
    for d in range(2, 21):
        p = q**d
        numerator = p - sum(k*n for k, n in counts.items() if d % k == 0)
        assert numerator % d == 0
        counts[d] = numerator // d
        growth = 1 + Q(3*p-1, (p-1)**2) / (1-delta)
        factor, series = power_sum(Interval.of(growth), counts[d])
        mass += moment * series * (1 / (4*delta*(1-delta)*(p-1)**2))
        moment *= factor
    assert Q(21, 20)**10 / q < Q(1, 6)
    mass += moment * Q(12, 55*q**21)
    assert mass.hi < Q(limit) * SCALE
    print("q =", q, "upper bound", mass.strings()[1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    large_fields()
    for q, x, bound in [(13, ".0105", ".911"), (16, ".0062", ".635"),
                        (17, ".006", ".600"), (19, ".005", ".528")]:
        linear_pairs(q, Q(x), bound)
