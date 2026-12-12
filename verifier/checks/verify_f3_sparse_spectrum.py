"""Shearer on the six low axes, then distortion for the remaining spectrum."""
from verify_four_degree_bounds import histogram_block, SCALE, power_up, primes, up
from verify_f3_quartic_replacements import low_spectrum_gap
from fractions import Fraction as F
from math import ceil

GAP = F(1568639953, 58773123072)


def evaluate(schedule, stop, multiplicity=1, prefix=((1, 3, 0), (2, 3, 0))):
    # For multiplicity k use t as the hinge in D, delta = k*t/(N-1).
    # Use a dummy degree 3 in histogram_block to suppress auxiliary counters.
    assert all(e >= 3 and 0 <= m <= primes(3, e) and t > 0 for e, m, t in schedule)
    hist = {(0, 0, 1): SCALE}
    mean = third = F(1)
    limit = max(t for e, m, t in schedule)
    charges = {}
    for e, m, t in list(prefix) + schedule:
        N = 3**e
        omega = F(N-1, N-1-multiplicity*t)
        assert 0 <= t < N-1 and omega <= N
        third = up(third*power_up(1+omega*F(7*N*N-2*N+1, (N-1)**3), m))
        for i in range(0, m, 128):
            size = min(m-i, 128)
            growth = (1+omega/(N-1))**size
            hist, correction = histogram_block(
                hist, limit, size, N, 3, omega/N, {(0, 0): SCALE*t})
            if t:
                numerator = mean*(growth-1)*(N-1)/omega - size*t + correction
                charges[e] = up(charges.get(e, 0)+multiplicity*numerator/(N-1-multiplicity*t))
            mean = up(mean*growth)
    if stop:
        delta = F(1, 3)
        J = 20
        cost = F(0)
        for e in range(stop+1, J+1):
            N = 3**e
            u = F(7*N*N-2*N+1, (N-1)**3)/(1-delta)
            growth = power_up(1+u, primes(3, e))
            cost = up(cost+multiplicity**3*third*(growth-1)*4/(27*u*(N-1)**3*delta**2*(1-delta)))
            third = up(third*growth)
        charges[J] = cost
        # For N >= 3**21, N*u <= 11 and 2*(N/(N-1))**3 <= 3.
        N = 3**(J+1)
        assert 3*(7+F(1, N*N)) <= 22*(1-F(1, N))**3
        assert 2*F(N, N-1)**3 < 3
        charges[J+1] = 3*multiplicity**3*third*F((J+1)**10, J**11*9**(J+1))/(1-F(J+2, J+1)**10/9)
    return {e: ceil(v*10**7) for e, v in charges.items()}


def middle_charge(a, b):
    """Upper bound for a projected family of multiplicity at most seven."""
    hist = {(0, 0, 1): SCALE}
    mean, cost = F(1), F(0)
    for e, m, h in [(3, 8, 1), (4, 18-a, 4), (5, 48-b, 16)]:
        N = 3**e
        omega = F(N-1, N-1-7*h)
        growth = (1+omega/(N-1))**m
        hist, correction = histogram_block(
            hist, 16, m, N, e, omega/N, {(0, 0): SCALE*h})
        hinge = mean*(growth-1)*(N-1)/omega - m*h + correction
        cost = up(cost+7*hinge/(N-1-7*h))
        mean = up(mean*growth)
    return ceil(cost*10**7)


def verify():
    low_spectrum_gap()
    for a, b in enumerate((33, 27, 20, 12, 4)):
        schedule = [(4, a, 40), (5, b, 96)]
        schedule += [(e, primes(3, e), t)
                     for e, t in enumerate((288, 768, 2187, 6561), 6)]
        charges = evaluate(schedule, 9)
        total = sum(charges.values())
        middle = middle_charge(a, b)
        print("full tail", a, b, charges, total, "middle", middle)
        assert total < GAP*10**7
        assert middle < 10**7
        assert F(middle, 10**7) + (2 if a else 1)*F(26, 19*27) < 1

    for a, b in enumerate((48, 45, 38, 31, 22, 11)):
        schedule = [(4, a, 48 if a == 5 else 40),
                    (5, b//2, 120 if a == 5 else 96), (5, b-b//2, 144)]
        charges = evaluate(schedule, 0)
        total = sum(charges.values())
        print("through degree five", a, b, charges, total)
        assert total < GAP*10**7

    # First failed schedule for six quartics without any higher primes.
    trial = evaluate([(4, 2, 40), (4, 4, 48)], 0)
    print("unresolved", trial)
    assert sum(trial.values()) > GAP*10**7


if __name__ == "__main__":
    verify()
