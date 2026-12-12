"""No finite covering by distinct proper monic moduli in F_9[x], all powers.

The small certificate uses just the Python standard library. --full rebuilds
the continuation with independent integer arithmetic (requires GNU C++).
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
import subprocess
import tempfile

u, v, r = Q(8,63), Q(1,9), Q(1,7)
SCALE = 10**13


def tail_check(k):
    delta = Q(39,100)
    p0 = 9**7
    assert Q(p0,p0-2)**k <= Q('1.000003')
    c = 2**k-1+Q(1,10000)
    assert Q(p0-1,p0-2)*(2**k-1+Q(3**k-2**k,p0-2**(k-1))) <= c
    c /= 1-delta
    a = Q('1.000003')*(k-1)**(k-1)/(k**k * delta**(k-1)*(1-delta))
    def exp_upper(x):
        assert 0 < x < 4
        s = t = Q(1)
        for i in range(1,37):
            t *= x/i
            s += t
        return s+t*x/(37-x)
    q = 9**(k-1)
    z = exp_upper(c/12)
    assert z < q
    b = a*(z-1)/(c*q**12*(1-z/q))
    for d in range(11,6,-1):
        z = exp_upper(c/d)
        b = z*b+a*(z-1)/(c*q**d)
    assert b <= {2:Q('5.59e-8'), 4:Q('2.50e-9')/262144**2}[k]


def schedule():
    # Interpolation knots in millionths, traversed in reverse order.
    knots = [[215190]*5+[240506]+[291139]*22+[392405]*8,
             [262724]*3+[295736]*17+[328748]*4+[350757]*146+[394773]*70,
             [351121]*20+[360287,390151,395030,457456]+[468212]*21,
             [416194]*16+[468220]*4+[478959]+[490000]*4,[490000]*15]
    counts = {}
    for d in range(1,7):
        n = 9**d-sum(j*m for j,m in counts.items() if d%j==0)
        assert n%d == 0
        counts[d] = n//d
    assert list(counts.values()) == [9,36,240,1620,11808,88440]
    for d in range(6,1,-1):
        m = counts[d]-1
        ticks = knots[d-2]
        for j in range(m,-1,-1):
            i,z = divmod(j*(len(ticks)-1),m)
            tick = ticks[-1] if j==m else ((m-z)*ticks[i]+z*ticks[i+1]+m//2)//m
            yield f'{9**d} {tick}\n'


def rebuild():
    source = Path(__file__).resolve().with_name('f9_root_kernel.cpp')
    with tempfile.TemporaryDirectory() as directory:
        exe = str(Path(directory)/'f9kernel.exe')
        subprocess.run(['g++','-std=c++17','-O3','-ftrapv',str(source),'-o',exe],check=True)
        out = subprocess.run([exe],input=''.join(schedule()),text=True,
                             stdout=subprocess.PIPE,check=True).stdout.splitlines()
    a,b = [Q(int(x),10**22) for x in out[0].split()]
    grid = {int(n):Q(int(y),10**16) for n,y in (line.split() for line in out[1:])}
    assert len(grid)==905 and grid[1]<=grid[2]
    t = grid[2]
    def price(n):
        if n>262144:
            return a*n+b*n*n
        return grid[n]
    # Positive linear depths 1,...,7 have multipliers 2,...,8.
    # The omitted terms are paid using the two full moments.
    law = {1:Q(1)}
    prices = [t]
    for h in range(10):
        assert sum(law.values())==(1-Q(1,9**7))**h
        cost = sum(p*max(0,price(n)-t) for n,p in law.items())
        for k,mean,coeff in [(1,Q(17,8),a),(2,Q(149,32),b)]:
            gap = mean**h-sum(p*n**k for n,p in law.items())
            assert gap>=0
            cost += coeff*gap
        prices.append(cost)
        if h<9:
            new = Counter()
            for n,p in law.items():
                for j in range(1,8):
                    new[n*(1+j)] += p*Q(8,9**j)
            law = new
    return tuple((x*SCALE).__ceil__() for x in prices)


@cache
def z(n):
    if not n:
        return Q(1)
    return z(n-1)-sum(comb(n-1,j-1)*r**j*z(n-j) for j in range(2,n+1))


@cache
def marked(n):
    # All n free axes have the extra forbidden first digit, no auxiliary axis.
    if n==0:
        return Q(1)
    return (1-r)*marked(n-1)-sum(2*comb(n-1,j-1)*r**j*marked(n-j)
                                 for j in range(2,n+1))


@cache
def deep(n):
    return marked(n)-sum(comb(n,j)*r**(j+1)*marked(n-j) for j in range(1,n+1))


@cache
def pinned(n,m):
    # m forbidden first digits. Restore u on each unmarked axis.
    return sum(comb(n-m,j)*u**j*deep(n-j) for j in range(n-m+1))


@cache
def leaf(k,g):
    n = k-2
    b = min(6,g-1)
    return sum(comb(b,m)*comb(6-b,n-m)*pinned(n,m) for m in range(n+1))/comb(6,n)


def coefficients(prices):
    # Evaluate the linear form at the basis vectors (initial unit, D_k, e_kd).
    t,*q = (Q(x,SCALE) for x in prices)
    assert len(q)==10 and q[0]==0 and min(q)>=0 and 0<=t<1
    def form(unit=0,D=0,e=None):
        s = [Q(unit),Q(unit)]
        for k in range(1,9):
            s.append(s[k]+int(k==D)-sum(comb(k,j)*r**(j+1)*s[k-j] for j in range(1,k+1)))
        @cache
        def S(k,d):
            if d==0:
                return s[k]
            return S(k,d-1)-u*S(k-1,d-1)+int(e==(k,d))
        return (t-1)*s[9]+sum(comb(9,k)*u**(9-k)*q[9-k]*S(k,k) for k in range(9))
    a = [Q(0)]+[-form(D=k) for k in range(1,9)]
    b = [sum(max(0,form(e=(k,d))) for d in range(1,k+1)) for k in range(9)]
    return form(unit=1),a,b


def verify(prices):
    c,a,b = coefficients(prices)
    assert a[1]<0<min(a[2:])
    assert all(z(n)>0 for n in range(10))
    assert all(marked(n)>0 and deep(n)>0 for n in range(7))
    for k in (6,7,8):
        assert all(leaf(k,g)>=leaf(k,g+1)>0 for g in range(1,8))
    # D_1 <= r^2. Reserve the (1,1) rows in D_6,D_7,D_8 only.
    c -= a[1]*r*r
    for k in range(2,9):
        for j in range(1,k+1):
            b[k+1-j] -= a[k]*comb(k,j)*r**(j+1)*(1-Q(1,9**j))/u
        if k>=6:
            b[k] += a[k]*k*u
    assert [k for k in range(2,9) if b[k]>0]==[4,5]
    c += sum(max(0,b[k])*u*r*((1+r)**(k-1)-1) for k in range(2,9))
    # Sum the three defect prices BEFORE minimizing over root multiplicities.
    def weight(k):
        return a[k]*Q(k*(k-1),504)
    rate = sum(a[k]*k*z(k-1)/36-4*u*weight(k)*leaf(k,1) for k in (6,7,8))
    assert rate>0 and u*u/2>=v*(8*u-1)
    gains = [9*rate*v*(8*u-1)]
    for g in range(2,9):
        gains.append(9*u**3*g*sum(weight(k)*leaf(k,g) for k in (6,7,8)))
    answer = 1+c-min(gains)
    scale = 10**12
    print('a up',*((x*scale).__ceil__() for x in a[1:]))
    print('B coefficients up',*((x*scale).__ceil__() for x in b[1:]))
    print('cost up', (c*scale).__ceil__())
    print('gains down', *((x*scale).__floor__() for x in gains))
    print('J up', (answer*scale).__ceil__())
    assert answer < Q('.999684')
    return answer


# Independent upper prices after rounding up at every integer update.
INTEGER = (17006405552, 0, 10291743507, 510951168832, 7067104977473, 61413035350578,
           320217641395244, 1140232151037355, 3563388100501129, 10418547354461558,
           29029718699932951)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true',help='Compile and replay the integer kernel')
    options = parser.parse_args()
    tail_check(2)
    tail_check(4)
    print('Integer replay, scale of the following bounds: 1e-12')
    if options.full:
        new = rebuild()
        print('rebuilt prices, scale 1e-13',new)
        assert new==INTEGER
    assert verify(INTEGER) <= Q('.999683492425')
