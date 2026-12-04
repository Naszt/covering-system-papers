"""Upper certificates for distinct coverings in maximal real cyclotomic rings.

All certificate arithmetic uses the upward integer grid from the full
cyclotomic verifier. No floating point participates in the proof.
"""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

from upper_arithmetic import (
    SCALE, add_norm_block, ceil_div, decimal_u, exp_u, multiply_u,
    power_u, prime_divisors, primes_up_to, rational_u,
)
from verify_general_cyclotomic import phi as uncached_phi, optimized_step


phi = lru_cache(None)(uncached_phi)
factors = lru_cache(None)(prime_divisors)


def frac_u(x):
    return rational_u(x.numerator, x.denominator)


def norm_two(n):
    while n % 2 == 0:
        n //= 2
    return n in (1, 3)


def capped_power(p, f, cap):
    result = 1
    while f:
        if f & 1:
            result = min(cap, result * p)
        f //= 2
        if f:
            p = min(cap, p * p)
    return result


def real_block(n, ell, cap=None):
    m, power = n, 1
    while m % ell == 0:
        m //= ell
        power *= ell
    if m <= 2:
        f, g = 1, 1
        e = phi(n) // 2
    else:
        f = phi(m)
        for p in factors(f):
            while f % p == 0 and pow(ell, f // p, m) == 1:
                f //= p
        if f % 2 == 0 and pow(ell, f // 2, m) == m - 1:
            f //= 2
        assert pow(ell, f, m) in (1, m - 1)
        assert all(pow(ell, f // p, m) not in (1, m - 1) for p in factors(f))
        assert phi(m) % (2 * f) == 0
        g = phi(m) // (2 * f)
        e = phi(power)
    assert e * f * g == phi(n) // 2
    q = ell ** f if cap is None else capped_power(ell, f, cap)
    return q, g


def small_blocks(n, cutoff, primes):
    exceptions = set(factors(n)) | {2, 3, 5, 7}
    small, late = [], []
    for ell in primes:
        if ell > cutoff:
            break
        if ell * ell > cutoff and ell not in exceptions and ell % n not in (1, n - 1):
            continue
        q, g = real_block(n, ell)
        if q <= cutoff:
            small.append((q, g))
        elif ell in exceptions:
            late.append((q, g))
    return sorted(small), sorted(late)


def normalized_tail(n, cutoff):
    """Both signs kn +/- 1, padding each position to phi(n)/2 ideals."""
    K = (cutoff - 1) // n
    assert K > 0
    h = Fraction(cutoff, cutoff - 2)
    degree = phi(n) // 2
    period = 210 // gcd(n, 210)
    count = sum(gcd(n*k+1,210) == 1 for k in range(1, period+1))
    assert count == sum(gcd(n*k-1,210) == 1 for k in range(1, period+1))
    theta = Fraction(2*count, period)
    lam = Fraction(4*degree,n)*h
    a = lam*theta
    assert a < 1
    coefficient = Fraction(4*degree,3*n*n)*h*h
    tail_sum = theta/((1-a)*K)+Fraction(2*count,K*K)
    return multiply_u(multiply_u(frac_u(coefficient), exp_u(frac_u(lam*2*count/K))), frac_u(tail_sum))


def two_sided_wheel():
    h, K = Fraction(101,100), 2100
    rows, steps = [], {}
    for r in range(210):
        d = gcd(r,210)
        gamma, period, count = Fraction(phi(d),d), 210//d, 48//phi(d)
        theta, lam = Fraction(2*count,period), 2*h*gamma
        a = lam*theta
        assert a == Fraction(808,875)
        assert sum(gcd(r*k+1,210)==1 for k in range(1,period+1)) == count
        assert sum(gcd(r*k-1,210)==1 for k in range(1,period+1)) == count
        if d not in steps:
            steps[d] = [0]+[exp_u(frac_u(lam/k)) for k in range(1,K+1)]
        product, partial = SCALE, 0
        for k in range(1,K+1):
            t = int(gcd(r*k+1,210)==1)+int(gcd(r*k-1,210)==1)
            if t:
                product = multiply_u(product,power_u(steps[d][k],t))
                partial += ceil_div(t*product,k*k)
        tail = multiply_u(product,exp_u(frac_u(lam*2*count/K)))
        tail = multiply_u(tail,frac_u(theta/((1-a)*K)+Fraction(2*count,K*K)))
        upper = multiply_u(frac_u(h*h*gamma/2),partial+tail)
        assert upper < 8*SCALE
        rows.append({'r':r,'D_upper':decimal_u(upper)})
    worst = max(rows,key=lambda r: r['D_upper'])
    return {'h':'101/100','K':K,'upper':8,'worst':worst,'rows':rows}


def analytic_large():
    # For n >= 100000, sqrt(n)>316 and log(210)/log(n-1)<1/2.
    assert 316**2 < 100000 and 210**2 < 99999
    assert Fraction(32*31,2*30**2) < Fraction(3,5)
    assert exp_u(rational_u(271,50)) < 227*SCALE
    upper = Fraction(1,3)+Fraction(4*227,3)*(Fraction(3,5*314)+Fraction(51,200*99998)+Fraction(8,100000))
    assert upper < Fraction(937,1000)
    return {'n_at_least':100000,'U_upper':decimal_u(frac_u(upper))}


def exception_certificate(n):
    assert n >= 202 and not norm_two(n)
    blocks = sorted(real_block(n,ell,10**20) for ell in set(factors(n))|{2,3,5,7})
    cost, product = 0, SCALE
    for q,g in blocks:
        assert q > 2
        cost,product = add_norm_block(cost,product,q,g)
    upper = cost+multiply_u(product,rational_u(32,3*n))
    return upper


def finite_small(n, cutoff, primes, optimized=False, zero_first=False):
    small,late = small_blocks(n,cutoff,primes)
    blocks = small+late
    if zero_first:
        q,g=blocks.pop(0)
        assert g==1 and q>=3
        prefix = SCALE+rational_u(3*q-1,(q-1)*(q-2))
    else:
        prefix = SCALE
    if optimized:
        value = normalized_tail(n,cutoff)
        for q,g in reversed(blocks):
            for _ in range(g):
                value=optimized_step(q,value)
        return multiply_u(prefix,value)
    cost,product=0,prefix
    for q,g in blocks:
        cost,product=add_norm_block(cost,product,q,g)
    return cost+multiply_u(product,normalized_tail(n,cutoff))


def main():
    wheel=two_sided_wheel()
    print('Wheel PASS',wheel['worst'],flush=True)
    large=analytic_large()
    print('Analytic PASS',large,flush=True)
    worst=(0,None)
    failures=[]
    checked=0
    for n in range(202,100000):
        if n%4==2 or norm_two(n):
            continue
        u=exception_certificate(n)
        checked+=1
        if u>=SCALE:
            failures.append(n)
        if u>worst[0]:worst=(u,n)
    print('Finite exceptions:',checked,'worst',worst[1],decimal_u(worst[0]),'failures',failures,flush=True)
    primes=primes_up_to(1000000)
    targets=set(range(5,202))|set(failures)
    rows=[]
    unresolved=[]
    for n in sorted(targets):
        if n%4==2 or norm_two(n):continue
        cutoff=100000
        upper=finite_small(n,cutoff,primes)
        method='delta=1/4'
        if upper>=SCALE:
            cutoff=1000000
            upper=finite_small(n,cutoff,primes,True,True)
            method='zero first layer and optimize remaining delta'
        row={'n':n,'cutoff':cutoff,'method':method,'U_upper':decimal_u(upper)}
        rows.append(row)
        if upper>=SCALE:unresolved.append(n)
    print('Small worst passed',max((x for x in rows if x['n'] not in unresolved),key=lambda x:x['U_upper']),flush=True)
    print('Handled separately by verify_small_real.py:',unresolved,flush=True)
    assert failures==[] and unresolved==[5,9]
if __name__=='__main__':main()
