"""Lower bounds by the smallest modulus. Only the 31+ case needs enumeration."""
from fractions import Fraction as F
from itertools import product
from math import lcm, prod


def caps(k):
    # Sort by the support on 3,5,7 and by v2 = 0, 1, >=2.
    rows = [[F(1), F(1,2), F(1,2)] for _ in range(8)]
    for m in range(8):
        factor = prod(p-1 for i,p in enumerate((3,5,7)) if m >> i & 1)
        rows[m] = [v/factor for v in rows[m]]
    for n in range(1,k):
        j = int(n%2 == 0)+int(n%4 == 0)
        m = sum(1<<i for i,p in enumerate((3,5,7)) if n%p == 0)
        a = n
        for p in (2,3,5,7):
            while a%p == 0:
                a //= p
        if a == 1:
            rows[m][j] -= F(1,n)
    assert all(min(row)>=0 for row in rows)
    return list(zip(*rows))


def early():
    a,b,c = caps(31)
    assert a[0] == b[0] == 0
    H = sum(a)+2*sum(b)
    assert 8*(1+H) <= 14
    D = lcm(*(x.denominator for x in a+b+c))
    print('H, denominator',H,D)
    pairs = [[j for j in range(1,8) if not i&j] for i in range(8)]
    B = [int(2*x*D) for x in b]
    C = [int(x*D) for x in c]
    high = cases = 0
    for mask in range(128):
        t = [int(x*D) if i and mask>>(i-1)&1 else 0 for i,x in enumerate(a)]
        for digits in product((0,1,2),repeat=7):
            bonus = []
            val = 0
            for side in (1,2):
                z = [0]+[t[i]+(B[i] if d==side else 0) for i,d in enumerate(digits,1)]
                u = [sum(z[j] for j in group) for group in pairs]
                val += sum(z[i]*(D-4*u[i]) for i in range(1,8))
                bonus.append(u)
            val += 2*sum(C[i]*max(0,D-8*min(bonus[0][i],bonus[1][i])) for i in range(8))
            high = max(high,val)
            cases += 1
    assert cases == 128*3**7
    result = F(high,2*D*D)
    print('max',result,cases)
    assert result < F(585,1000)
    return result


def main():
    T = F('13.11381')
    E = F('.00002413')
    v = early()
    R = [(F(1,8)-E)/T,(1-E)/(19+T),(1-v-E)/T]
    print('5; 11,13,17,19; 31+',list(map(float,R)))
    assert R[0] > F('.00953')
    assert R[1] > F('.03113')
    assert R[2] > F('.0317')


if __name__ == "__main__":
    main()
