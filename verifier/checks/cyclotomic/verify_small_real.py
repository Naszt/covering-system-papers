"""Replay the fixed certificates for the real conductors 5 and 9.

Run with Python 3, mpmath, numpy and numba. Stage parameters and the analytic
tail are those printed in the cyclotomic covering paper. No search is used.
"""

from fractions import Fraction
from math import gcd

import mpmath as mp
import numpy as np
from numba import njit

from upper_arithmetic import primes_up_to


def spectrum(conductor, cutoff):
    degree = 2 if conductor == 5 else 3
    norms = []
    for prime in primes_up_to(cutoff):
        if conductor % prime == 0:
            norms.append(prime)
        elif prime % conductor in (1, conductor - 1):
            norms.extend([prime] * degree)
        elif prime**degree <= cutoff:
            norms.append(prime**degree)
    return sorted(norms)


def tail_factor(conductor, cutoff):
    degree, period = (2, 30030) if conductor == 5 else (3, 630)
    residues = sum(
        gcd(a, period) == 1 and a % conductor in (1, conductor - 1)
        for a in range(period)
    )
    assert residues == (2880 if conductor == 5 else 48)
    iv = mp.iv.mpf
    mass = degree * residues
    density = iv(mass) / period
    growth = iv(4) / 3 * (3 + iv(10) / cutoff)
    assert (growth * density).b < 1
    return (
        (iv(4) / 3) / (1 - iv(2) / cutoff)**2
        * mp.iv.exp(growth * mass / cutoff)
        * (density / ((1 - growth * density) * cutoff) + iv(mass) / cutoff**2)
    )


def verify_conductor_9():
    cutoff, last_convex, depth, cap = 100000, 997, 12, 251
    norms = spectrum(9, cutoff)
    assert len(norms) == 9584 and norms[:8] == [3, 8, 17, 17, 17, 19, 19, 19]
    iv = mp.iv.mpf
    distribution = {1: iv(1)}
    mean, second, third = iv(1), iv(1), iv(1)
    early, later = iv(0), iv(0)
    for i, p in enumerate(norms):
        delta = iv(1) / 4 if i else iv(0)
        denominator = (p - 2) * (1 - delta)
        if i and p <= last_convex:
            threshold = 1 + delta * (p - 2)
            clipped = sum(
                prob * (state if 4 * state <= p + 2 else threshold)
                for state, prob in distribution.items()
            )
            early += (mean - clipped) / denominator
        elif i:
            later += iv(256) / (81 * (p - 2)**3) * (third - 3 * second + 3 * mean - 1)
        if p <= last_convex:
            survival = iv(p - 1) / (p * denominator)
            weights = [1 - survival]
            for _ in range(1, depth):
                weights.append(survival * (1 - iv(1) / p))
                survival /= p
            weights.append(survival)
            updated = {}
            for state, prob in distribution.items():
                for a, mass in enumerate(weights):
                    target = min(cap, state * (1 + a))
                    updated[target] = updated.get(target, iv(0)) + prob * mass
            distribution = updated
        mean *= 1 + 1 / denominator
        second *= 1 + iv(3 * p - 1) / ((p - 1) * denominator)
        third *= 1 + iv(7 * p * p - 2 * p + 1) / ((p - 1)**2 * denominator)
    tail = second * tail_factor(9, cutoff)
    total = early + later + tail
    for value, bound in zip(
        (early, later, tail, total),
        ("0.54725541", "0.17711924", "0.13121208", "0.85558673"), strict=True
    ):
        assert value.b < iv(bound).a
    print("R9+ total:", total)


@njit(cache=False)
def down(value):
    return max(0.0, np.nextafter(value, -np.inf))


@njit(cache=False)
def up(value):
    return np.nextafter(value, np.inf)


@njit(cache=False)
def directed_finite(norms, numerators, denominators, states, targets):
    # Probabilities and the clipped expectation are bounded below. Complete
    # moments, the stage cost and their sum are bounded above.
    probs = np.zeros(len(states))
    probs[0] = 1.0
    mean, second, finite = 1.0, 1.0, 0.0
    for i in range(len(norms)):
        p = float(norms[i])
        d = float(numerators[i]) / float(denominators[i])
        low = down((p - 2) * down(1 - up(d)))
        high = up((p - 2) * up(1 - down(d)))
        if i:
            threshold = down(1 + down(down(d) * (p - 2)))
            clipped = 0.0
            for j in range(len(states)):
                clipped = down(clipped + down(probs[j] * min(float(states[j]), threshold)))
            finite = up(finite + up(up(mean - clipped) / low))
        survival = down((p - 1) / up(p * high))
        zero = down(1 - up((p - 1) / down(p * low)))
        following = np.zeros(len(states))
        for j in range(len(states)):
            following[j] = down(zero * probs[j])
        geometric = down(1 - up(1 / p))
        for a in range(1, targets.shape[0]):
            mass = survival if a == targets.shape[0] - 1 else down(survival * geometric)
            for j in range(len(states)):
                k = targets[a, j]
                following[k] = down(following[k] + down(mass * probs[j]))
            survival = down(survival / p)
        probs = following
        mean = up(mean * up(1 + up(1 / low)))
        second = up(second * up(1 + up((3 * p - 1) / down((p - 1) * low))))
    return finite, second


def verify_conductor_5():
    cutoff, depth, cap = 1000000, 7, 500002
    norms = spectrum(5, cutoff)
    assert len(norms) == 78510
    assert norms[:21] == [
        4, 5, 9, 11, 11, 19, 19, 29, 29, 31, 31, 41, 41, 49, 59, 59, 61, 61, 71, 71, 79,
    ]
    early = (
        "0 0 1/7 1/9 1/9 3/17 3/17 7/27 7/27 7/29 7/29 "
        "11/39 11/39 11/47 15/57 15/57 15/59 15/59 17/69 17/69 23/77"
    )
    params = list(map(Fraction, early.split()))
    table = (
        313, 320, 333, 341, 334, 354, 355, 365, 358, 355, 349, 356, 344, 334,
        318, 298, 279, 258, 243, 223, 203, 183, 163, 143, 125, 107, 92, 100,
    )
    for p in norms[len(params):]:
        group = (p * p // (79 * 79)).bit_length() - 1
        assert 0 <= group < len(table)
        params.append(Fraction(table[group], 1000))
    support = {1}
    for prime in (2, 3, 5, 7):
        for base in tuple(support):
            power = base * prime
            while power < cap:
                support.add(power)
                power *= prime
    states = np.array(sorted(support | {cap}), dtype=np.int64)
    assert len(states) == 1071
    multipliers = np.arange(1, depth + 2, dtype=np.int64)[:, None]
    successors = np.minimum(states * multipliers, cap)
    targets = np.searchsorted(states, successors)
    assert np.array_equal(states[targets], successors)
    finite, second = directed_finite(
        np.array(norms, dtype=np.int64),
        np.array([d.numerator for d in params], dtype=np.int64),
        np.array([d.denominator for d in params], dtype=np.int64),
        states,
        targets,
    )
    tail = mp.iv.mpf(float(second)) * tail_factor(5, cutoff)
    total = mp.iv.mpf(float(finite)) + tail
    assert mp.iv.mpf(float(finite)).b < mp.iv.mpf("0.979016958").a
    assert tail.b < mp.iv.mpf("0.013703188").a
    assert total.b < mp.iv.mpf("0.992720145").a
    print("R5+ total upper:", total.b)


if __name__ == "__main__":
    mp.iv.dps = 65
    verify_conductor_9()
    verify_conductor_5()
