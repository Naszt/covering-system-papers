"""Odd 30, no 42. Capacity checks on the family without 72, then projection
on the original family. Reuses the certified post-37 bound from p_tail88.
"""
from reciprocal_min18_miss42_odd30 import check, verify, T
from reciprocal_min18_p_projection88 import beta, prices
from reciprocal_min18_with20_prune import B_EXCESS, TAIL_ERR
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
price=prices()

def capacity():
    assert check([],833,F('.71231'),(72,))<=F('.71231')
    for m in (75,80,84,90,96,100,105,120,126):
        verify((72,m))
    verify((72,),odd=(126,))
    for h in (1,3):
        verify((72,),((96,h),))
    for m in (84,168):
        verify((72,),((m,1),))
    verify((72,168),((84,3),))
    verify((72,),((84,3),(168,3)))
    verify((72,168),bound=F('.70635'))
    assert F('.70635')+F(1,168)-F('9.95')/504<T
    for extra,fixed,q,L in [
        ((),(),'.69897',1350),
        ((),((84,3),),'.69376',4200),
        ((),((168,3),),'.69637',2100),
        ((168,),(),'.69302',2100)]:
        verify((72,75)+extra,fixed,bound=F(q))
        assert F(q)+F(1,75)-F('9.95')/L<T
    for m in (126,168):
        hits=F(1,2100)+F(1,lcm(m,75))
        assert F('.69897')+F(1,75)-F('9.95')*hits<T

def projection():
    # Retain only these binary depths and ternary first digits.
    fixed={18:(2,0),20:(4,1),24:(4,0),30:(2,1),36:(2,0),40:(2,1),
           45:(1,0),48:(4,0),50:(2,1),54:(2,0),60:(1,0),70:(2,1),
           75:(1,0),80:(2,1),84:(4,2),90:(1,0),96:(2,0),100:(2,1),
           105:(1,0),120:(1,0),126:(2,0)}
    rows=sorted(fixed)
    trit={18:0,24:1,36:0,45:2,48:1,54:0,75:2,84:1,105:2,126:2}
    def val(b,h,a):
        active=[]
        for n in rows:
            d=gcd(n,b)
            if d%5==0 or d%7==0: continue
            if gcd(d,32)>fixed[n][0] or (h-fixed[n][1])%gcd(d,32):continue
            if d%3==0 and (d%9==0 or trit.get(n)!=a):continue
            active.append(n)
        q=sum((F(gcd(b,n),n) for n in active),F(0))
        for x,y in combinations(active,2):
            L=lcm(x,y)
            if (x%2==0 and y%2==0 and fixed[x][0]>=2 and fixed[y][0]>=2 and (fixed[x][1]-fixed[y][1])%2):continue
            if x in trit and y in trit and trit[x]!=trit[y]:continue
            if L*100>995*max(x,y):q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    for i,j,k,l in product(range(4),range(3),range(2),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,4)) for a in range(gcd(b,3)))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==3),(3,j==2),(5,k),(7,l)] if v)
        fee+=w*price(r,bonus)

    return fee

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    capacity()
    fee=projection()
    assert beta==F(22,25) and TAIL_ERR==F('.002108')
    assert beta>(1-beta)*F('7.33')
    lower=1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)
    assert fee<F('.00512536') and lower>F('.712879')
    delta=F('.0016')
    assert F('9.95')*delta>F(1,72)
    assert F('.71231')+F(1,72)-F('8.33')*delta<F('.712879')
    print('All checks passed. Fee',float(fee),'lower bound',float(lower))
