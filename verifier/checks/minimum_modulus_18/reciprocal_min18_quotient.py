"""Selected early rows on a finite quotient. Uses the certified 0.00522 tail."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm, prod
from reciprocal_min18_overlap import A, beta, price, primes
from reciprocal_min18_packing import residues

Q = 21600
K = (18,20,24,30,36,40,42,45,48,50,54,60,70,72,80,84,90,96,100,105,
     108,120,126,135,140,144,150,160,162,168,180,192,200,210,216,225,240,
     252,288,294,300,315,320,324,336,360,400,432,450,504,576,600,675,720,
     735,750,882)
phi = lru_cache(None)(price())
def smooth(n):
    for p in primes:
        while n%p==0:
            n//=p
    return n==1

def groups():
    for d in range(1,Q+1):
        if Q%d:continue
        mass=F(1,d)*prod(F(p,p-1) for p in primes if (Q//d)%p)
        for z in range(1,8):
            if gcd(z,Q//d)==1:
                yield (d,z),F(1,d*z)
                mass-=F(1,d*z)
        yield (d,8),mass

def verify(rows,lower,show=False):
    # f is the conditional sum of row indicators for the reference positions.
    D=lcm(*rows)
    f=[0]*Q
    for m,a in rows.items():
        assert m>=18 and smooth(m)
        d=gcd(m,Q)
        for x in range(a%d,Q,d):
            f[x]+=D//m*d
        if show:print(m,d,a%d)
    c=sum(F(1,m) for m in rows)
    assert min(f)>=0 and max(f)<=D and sum(f)==D*Q*c
    allmass=dict(groups())
    assert sum(allmass.values())==A
    rem=allmass.copy()
    for n in list(rows)+[i for i in range(1,18) if smooth(i)]:
        d=gcd(n,Q)
        rem[d,min(n//d,8)]-=F(1,n)
    assert min(rem.values())>=0
    table={z:[max(0,D-z*(D-t)) for t in f] for z in range(1,8)}
    table[8]=[D if t==D else 0 for t in f]
    fee=extra=F(0)
    for (d,z),mass in allmass.items():
        q=F(min(sum(table[z][a::d]) for a in range(d)),D*(Q//d))
        fee+=mass*phi(q)
        extra+=rem[d,z]*max(0,1-beta-q)
    bound=(1-beta)*(1-c)-fee-extra-F('.00522')
    gap=bound-beta*F('.030933078776')
    print(len(rows),max(rows),c,'fee, extra, S, gap',
          *(float(t) for t in (fee,extra,1+bound/beta,gap)))
    assert bound>beta*(F(lower)-1)
    return fee,extra,gap

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError("Assertions required")
    # All m below 2048 have exponents at most 10.
    pairs=sorted((m,a) for a,m in residues(10) if m<2048)
    ref=dict(pairs)
    assert len(ref)==len(pairs) and len(K)==len(set(K))==57
    fee,extra,gap=verify({m:ref[m] for m in K},'1.030973','--list' in sys.argv)
    assert fee<F('.007952285') and extra<F('.020007413') and gap>F('.00003459')
    assert pairs[69][0]==640<pairs[70][0] and pairs[99][0]==1215<pairs[100][0]
    verify(dict(pairs[:70]),'1.030945')
    _,_,gap=verify(dict(pairs[:100]),'1.031975')
    assert gap>F('.00088564')>F(1,1152)
