"""Rational upper bounds for the minimum modulus degree, including the infinite tail."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, prod


@cache
def primes(q, e):
    return (q**e - sum(j*primes(q, j) for j in range(1, e) if e % j == 0)) // e


def linear_gap(q, k):
    v = [1 - F(1, (q-1)*(1 if i < k else q)) for i in range(q)]
    t = [1/((q-1)*p) for p in v]
    single_sum = sum(prod(t[i] for i in s) for m in range(2,q+1)
                     for s in combinations(range(q), m))
    paired = 3*prod(t) if q == 4 else sum(prod(t[j] for j in range(5) if j != i)
                                          for i in range(5))
    return prod(v)*(1-single_sum+paired)


def low_data(q, c):
    axes = [e for e in range(1,c) for _ in range(primes(q,e))]
    spectrum = [q**e for e in axes]
    coeff = [1] + [0]*(2*c-1)
    for e in axes:
        for n in range(e, len(coeff)):
            coeff[n] += coeff[n-e]
    low = prod(F(n, n-1) for n in spectrum) - sum(F(a,q**k) for k,a in enumerate(coeff))
    H = prod(1 + F(3*n-1,(n-1)**2) for n in spectrum)
    small = [()]
    for e in axes:
        small = [u + (a,) for u in small
                 for a in range((c-1-sum(j*b for j,b in zip(axes,u)))//e + 1)]
    U = sum(prod((a+1+F(1,n-1))/n**a for n,a in zip(spectrum,u)) for u in small)
    V = sum(F(1, prod(n**max(a,b) for n,a,b in zip(spectrum,u,v)))
            for u in small for v in small)
    return low, H, U, V


def geometric(r, m):
    return (r**m-1)/(r-1)


SCALE = 10**32


def up(x):
    return F(-(-x.numerator*SCALE // x.denominator), SCALE)


def power_up(r, m):
    result, base = F(1), up(r)
    while m:
        if m & 1:
            result = up(result*base)
        m //= 2
        base = up(base**2)
    return result


def bounds(q, c):
    low, H, U, V = low_data(q, c)
    N, m = q**c, primes(q,c)
    a = F(1,N-1)
    r = 1+F(4,3)*F(3*N-1,(N-1)**2)
    s = 1+F(4,3)*a
    middle = F(4,3)*(a*a*H*geometric(r,m)-2*a*U/N*geometric(s,m)+F(m,N*N)*V)
    H = up(H*r**m)
    high = F(0)
    J = 16
    for e in range(c+1, J+1):
        N, m = q**e, primes(q,e)
        u = F(3,2)*F(3*N-1,(N-1)**2)
        factor = power_up(1+u,m)
        high = up(high + F(9,8)*H*(factor-1)/(u*(N-1)**2))
        H = up(H*factor)
    ratio = F(J+2,J+1)**4/q
    tail = F(9,4)*H*F((J+1)**4, J**5*q**(J+1))/(1-ratio)
    result = (low, middle, high, tail)
    assert sum(result) < F(97,100)
    print(q, "upper charges in millionths (rounded up):",
          [-(-x.numerator*10**6//x.denominator) for x in result])


if __name__ == "__main__":
    assert linear_gap(4,0) == F(721,20736)
    assert linear_gap(5,0) == F(153487,1600000)
    assert linear_gap(5,1) == F(4029,320000)
    t = F(5,19)
    gap = F(19,20)**5 * (1-sum(comb(5,s)*t**s for s in range(2,6))+15*t**4+10*t**5)
    assert gap-F(5,4)**5/24 == F(1201751,76800000)
    bounds(4,4)
    bounds(5,3)
