"""Exact certificate for four prime blocks and the infinite second moment tail."""
from fractions import Fraction as F
from math import isqrt, factorial

S = 10**24
P = 10**7


def up(n, d):
    return (n+d-1)//d


def exp_upper(x):
    return sum(x**j/factorial(j) for j in range(100))+2*x**100/factorial(100)


def check():
    sieve = bytearray([1])*(P+1)
    for q in range(2, isqrt(P)+1):
        if sieve[q]:
            sieve[q*q::q] = bytes((P-q*q)//q+1)
    A, N, corr = F(3), 3, F(1)
    for q in (2, 3):
        corr *= 1-F(1,q*q)
    rows = []
    for lo, hi in [(3,7),(7,23),(23,89),(89,P)]:
        M, H, D, first, prime_sum = S, 0, 0, None, F(0)
        for q in range(lo+1,hi+1):
            if not sieve[q]:
                continue
            N += 1
            if first is None:
                first = q
            if q <= 1000:
                corr *= 1-F(1,q*q)
            if hi <= 23:
                prime_sum += F(1,q)
            D += up(H*H, q*q*S)
            H += up(S-H,q)
            M = up(M*q,q-1)
        M = F(M,S)
        rows.append((hi,A,M/first,M*M*F(D,S),M-1-prime_sum))
        A *= M

    c = F(1)
    for hi,a,k,d,rest in reversed(rows):
        v = c*a/88
        assert 0 < v < 1
        if hi <= 23:
            assert rest <= k and (hi+1)*v <= 1
            b = k
        else:
            b = F('0.07276' if hi == P else '0.05009')
            # (1-v)y^2 - (k+2v-vb)y + 2vb-D is nonnegative.
            assert (k+2*v-v*b)**2 <= 4*(1-v)*(2*v*b-d)
        c *= 1-a*b
        print(hi, 'A K D v b c:', *(float(z) for z in (a,k,d,v,b,c)))
    assert c > F('0.01546')
    assert N == 664580 and A < F('28.71') and corr < F('0.61')
    assert exp_upper(F('13.4')) < N and exp_upper(F('2.59')) < F('13.4')
    L = F('14.48')
    assert F(1,1-6/(N*L)) < F('1.00001')
    tail = (F('0.61')*F('28.71')**3*F('1.00001')/(N*L**2)
            * (F(1,N)+sum(F(factorial(4),factorial(4-j))/L**j for j in range(5))))
    print('tail, gap:', float(tail), float((c*F('.249')-tail)/88))
    assert tail < F('0.00014')
    assert (F('.01546')*F('.249')-F('.00014'))/88 > F('.000042')
    assert (F('.251')-F(1,6))*F('.001') > F('.000042')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
