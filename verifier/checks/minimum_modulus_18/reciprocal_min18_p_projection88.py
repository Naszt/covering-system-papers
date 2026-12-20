"""Conditional projection charges in branch P, using plans from p_tail88."""
from reciprocal_min18_p_tail88 import F, plans, beta, A
from itertools import product
from math import prod,gcd
from functools import lru_cache

# First 8 prime supports, with extra rank-two credits on the 7-smooth part.
def prices():
    ps=(11,13,17,19,23,29,31,37)
    terms=[]
    for J in range(1,256):
        C=D=H=F(0)
        for t,gg,oo in plans:
            V=L=F(t,10**8)
            for i in map(int,oo):
                p=ps[i]
                g=int(gg[i])
                assert 0<=g<=2
                w=F(p-1,p-1-g)
                if J>>i&1:
                    V*=w
                    cut=L*w
                    L*=w*F(p-1,p)
                    c=V-cut*(0,1,F(3,2))[g]/A
                    d=V-cut*min(1,g)
                    h=cut*(g==2)/A
                else:
                    L*=1-w/p
            C+=c;D+=d;H+=h
        assert D>=0 and H>=0
        if C>beta:
            terms.append((C-beta,D,H,prod(p-1 for i,p in enumerate(ps) if J>>i&1)))
    @lru_cache(None)
    def price(r,bonus):
        return sum(max(F(0),c-d*r-h*bonus)/m for c,d,h,m in terms)
    return price

fixed=[(18,0,0),(24,0,1),(36,2,1),(48,4,1),(54,0,3),(42,0,2),
       (20,1,0),(28,3,0),(40,1,0),(56,3,0),(80,1,0),(96,12,1),
       (100,1,0),(90,0,6),(70,1,0),(60,1,0),(72,2,4)]
def calc(b):
    R=[]
    for h in range(gcd(b,32)):
        for j in range(gcd(b,27)):
            q=F(0)
            for n,k,a in fixed:
                if n==60 and b%3==0:continue
                if n in (72,80) and b%8==0:continue
                if (k-h)%gcd(b,n,32) or (a-j)%gcd(b,n,27) or gcd(b,n,35)>1:continue
                q+=F(gcd(b,n),n)
            R.append(q)
    return min(R)

def total():
    fee=F(0)
    price=prices()
    T=(5,3,2,1)
    ps=(2,3,5,7)
    for v in product(*(range(t+1) for t in T)):
        b=prod(p**i for p,i in zip(ps,v))
        w=prod(F(p,p-1) if i==j else F(1) for p,i,j in zip(ps,v,T))/b
        r=calc(b)
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in ps if q<p))
        fee+=w*price(r,bonus)
    return fee
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    assert sum(t for t,g,k in plans)==10**8 and beta==F(22,25)
    fee=total()
    assert fee<F('.004080')
    assert beta>(1-beta)*F('7.33')
    bound=((1-beta)*(1-F(20767,28800))-F('.004080')-F('.002108'))/beta
    print('conditional S',float(1+bound))
    assert bound>F('.031003')>F('.030933078776')
    print('projection cost',float(fee))
