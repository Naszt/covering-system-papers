"""Independent q=11 certificate replay; Python standard library only.

No search, FFT, floating-point arithmetic, or external project imports.
Exact integer box convolutions compute the linear rank moments. Fixed-point
intervals, rounded outward after every operation, propagate all finite blocks.
All degrees above 20 are charged by the rational analytic tail in the proof.
The default invocation is read-only. --json prints the full replay to stdout.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from fractions import Fraction as Q


PRECISION = 70
SCALE = 10**PRECISION


class Interval:
    """Endpoints are integers divided by SCALE; signed operations supported."""

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @classmethod
    def of(cls, value):
        if isinstance(value, cls):
            return value
        value = Q(value)
        n, d = value.numerator * SCALE, value.denominator
        return cls(n // d, -((-n) // d))

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) + -self

    def __mul__(self, other):
        other = self.of(other)
        products = [a*b for a in (self.lo, self.hi)
                    for b in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, -((-max(products)) // SCALE))

    __rmul__ = __mul__

    def strings(self):
        def decimal(n):
            sign = "-" if n < 0 else ""
            whole, frac = divmod(abs(n), SCALE)
            return f"{sign}{whole}.{frac:0{PRECISION}d}"
        return [decimal(self.lo), decimal(self.hi)]


def power_sum(f, n):
    """Return (f**n, sum(f**j for j<n)) by binary recursion."""
    if n == 0:
        return Interval.of(1), Interval.of(0)
    v, s = power_sum(f, n // 2)
    square, total = v*v, s*(1+v)
    return (square*f, total+square) if n % 2 else (square, total)


def box_convolution(poly, moment, rank, h):
    """Convolve with 1_[0,h]^moment and crop to [0,rank]^moment."""
    side = rank + 1
    result = poly[:]
    for axis in range(moment):
        stride = side**axis
        previous, result = result, [0]*len(result)
        for index, value in enumerate(previous):
            digit = (index // stride) % side
            result[index] = value
            if digit:
                result[index] += result[index-stride]
            if digit > h:
                result[index] -= previous[index-(h+1)*stride]
    return result


def kernel_multiply(poly, moment, rank):
    """Exact convolution with (10*11**(rank-1))*K_m, using nested boxes."""
    out = [-11**(rank-1)*v for v in poly]
    for h in range(1, rank+1):
        coefficient = 11**(rank-h)
        if h < rank:
            coefficient -= 11**(rank-h-1)
        box = box_convolution(poly, moment, rank, h)
        out = [a+coefficient*b for a, b in zip(out, box)]
    assert min(out) >= 0
    return out


def direct_multiply(poly, moment, rank):
    """Separate positive convolution, used only for a small exact self-test."""
    side = rank+1
    indices = list(itertools.product(range(side), repeat=moment))
    flat = lambda a: sum(v*side**j for j, v in enumerate(a))
    out = [0]*len(poly)
    for a in indices:
        value = poly[flat(a)]
        if not value:
            continue
        for b in indices:
            h = max(b)
            target = tuple(x+y for x, y in zip(a, b))
            if h and max(target) <= rank:
                out[flat(target)] += value*11**(rank-h)
    return out


def initial_data(rank=10):
    z = [1]
    for n in range(1, 12):
        z.append(99*z[-1]-sum(math.comb(n-1, s-1)*11**s*z[n-s]
                              for s in range(2, n+1)))
    assert min(z) > 0
    Z = [Q(v, 100**n) for n, v in enumerate(z)]
    A = [Z[11-s]/Z[11] for s in range(12)]
    atoms = [0, Q(11, 100), Q(352, 1000), Q(9086, 10000)]
    F = [Q(1)]
    L = [[Q(1)]*(rank+1)]
    denominator = 10*11**(rank-1)
    for moment in (1, 2, 3):
        F.append(sum(math.comb(11, s)*A[s]*atoms[moment]**s
                     for s in range(12)))
        poly = [1]+[0]*((rank+1)**moment-1)
        values = [Q(0)]*(rank+1)
        diagonal = sum((rank+1)**j for j in range(moment))
        for s in range(12):
            prefix = box_convolution(poly, moment, rank, rank)
            coefficient = math.comb(11, s)*A[s]/denominator**s
            for D in range(rank+1):
                values[D] += coefficient*prefix[D*diagonal]
            if s < 11:
                poly = kernel_multiply(poly, moment, rank)
        assert all(0 <= values[D] <= values[D+1] <= F[moment]
                   for D in range(rank))
        L.append(values)
    for D in range(rank+1):
        independent = 1+sum(
            math.comb(11, s)*A[s]*sum(
                Q(math.comb(n-1, s-1), 10**s*11**(n-s))
                for n in range(s, D+1))
            for s in range(1, min(11, D)+1))
        assert independent == L[1][D]
    return z, F, L


def self_test():
    for moment in (1, 2, 3):
        poly = [1]+[0]*(4**moment-1)
        for _ in range(11):
            fast = kernel_multiply(poly, moment, 3)
            assert fast == direct_multiply(poly, moment, 3)
            poly = fast
    # Check interval signs and power-sum recursion against exact rationals.
    for a in (Q(-7, 3), Q(0), Q(8, 13)):
        for b in (Q(-1, 7), Q(11, 3)):
            interval = Interval.of(a)*Interval.of(b)
            assert interval.lo <= a*b*SCALE <= interval.hi
    f = Q(13, 11)
    for n in range(13):
        v, s = power_sum(Interval.of(f), n)
        assert v.lo <= f**n*SCALE <= v.hi
        exact_sum = sum(f**j for j in range(n))
        assert s.lo <= exact_sum*SCALE <= s.hi


def atoms(p):
    return [Q(0), Q(1, p-2), Q(3*p-1, (p-1)*(p-2)),
            Q(7*p*p-2*p+1, (p-1)**2*(p-2))]


def certificate_blocks():
    counts = {}
    for d in range(1, 21):
        numerator = 11**d-sum(k*n for k, n in counts.items() if d % k == 0)
        assert numerator % d == 0
        counts[d] = numerator // d
    blocks = [
        (2, 14, "0.163", 3, 3), (2, 14, "0.203", 2, 4),
        (2, 14, "0.259", 2, 4), (2, 13, "0.333", 2, 4),
        (3, 110, "0.225", 2, 7), (3, 110, "0.266", 2, 7),
        (3, 110, "0.318", 2, 7), (3, 110, "0.382", 2, 6),
        (4, 908, "0.304", 3, 7), (4, 908, "0.380", 3, 7),
        (4, 907, "0.361", 2, 10), (4, 907, "0.421", 2, 10),
        (5, 32208, "0.416", 3, 9), (6, 295020, "0.445", 3, None),
        (7, 2783880, "0.468", 3, None),
    ]
    blocks += [(d, counts[d], "0.5", 3 if d <= 9 else 2, None)
               for d in range(8, 21)]
    for d in range(2, 21):
        assert sum(n for e, n, *_ in blocks if e == d) == counts[d]
    return blocks


def verify():
    self_test()
    z, F, L = initial_data()
    N = [Interval.of(1) for _ in range(4)]
    eta = Interval.of(0)
    rows = []
    for d, n, delta_text, m, D in certificate_blocks():
        p, delta = 11**d, Q(delta_text)
        assert 0 < delta <= Q(1, 2)
        local = atoms(p)
        V, multipliers = [Interval.of(n)], [Interval.of(1)]
        for ell in range(1, 4):
            v, s = power_sum(Interval.of(1+local[ell]/(1-delta)), n)
            multipliers.append(v)
            V.append(N[ell]*s)
        linear = F if D is None else [L[ell][D] for ell in range(4)]
        H = sum((-1)**(m-ell)*math.comb(m, ell)*Interval.of(linear[ell])*V[ell]
                for ell in range(m+1))
        assert H.lo >= 0
        coefficient = Q((m-1)**(m-1), m**m*(p-2)**m)/delta**(m-1)/(1-delta)
        cost = Interval.of(coefficient)*H
        if D is not None:
            cost += Interval.of((F[1]-L[1][D])/((p-2)*(1-delta)))*V[1]
        eta += cost
        N = [a*b for a, b in zip(N, multipliers)]
        rows.append(dict(degree=d, count=n, delta=delta_text, moment=m,
                         rank=D, cost_interval=cost.strings(),
                         cumulative_interval=eta.strings()))
    # The complete infinite tail is bounded by a rational geometric series.
    assert Q(21, 20)**10/11 < Q(1, 6)
    tail = Interval.of(F[2]*Q(12, 5*11**22))*N[2]
    total = eta+tail
    lower = Q("0.9716986263906776791132028127998708535366371")
    upper = Q("0.9716986263906776791132028127998708535366373")
    assert lower*SCALE <= total.lo <= total.hi <= upper*SCALE
    assert total.hi < Q(972, 1000)*SCALE
    assert tail.hi < Q("0.0000000000000009620646933")*SCALE
    return dict(q=11, precision=PRECISION, exact_z=z,
                full_linear=[str(v) for v in F],
                truncated_linear=[[str(v) for v in row] for row in L],
                blocks=rows, tail_interval=tail.strings(),
                total_interval=total.strings(), proved_upper="0.972")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print all exact data and intervals")
    args = parser.parse_args()
    result = verify()
    if not args.json:
        result = {k: result[k] for k in ("q", "tail_interval", "total_interval", "proved_upper")}
    print(json.dumps(result, ensure_ascii=False, indent=2))
