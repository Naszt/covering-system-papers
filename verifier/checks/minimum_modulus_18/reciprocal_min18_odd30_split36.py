"""Correction for the split of 36 and 72. Retain the binary depth of 24 and 48.
Adapted from reciprocal_min18_odd30_need72.py. No use of the earlier need72 result.
"""
from reciprocal_min18_miss42_odd30 import check, verify, T
from reciprocal_min18_p_projection88 import beta, prices
from reciprocal_min18_with20_prune import B_EXCESS, TAIL_ERR
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
price=prices()

def projection(n,h,c):
    # Retain only these binary depths and ternary first digits.
    fixed={18:(2,0),20:(4,1),24:(8,0),30:(2,1),36:(4,h),40:(2,1),
           45:(1,0),48:(8,4),50:(2,1),54:(2,0),60:(1,0),70:(2,1),
           72:(4,2-h),75:(1,0),80:(2,1),84:(4,2),90:(1,0),96:(2,0),100:(2,1),
           105:(1,0),120:(1,0),126:(2,0)}
    del fixed[n]
    rows=sorted(fixed)
    trit={72:0,18:0,24:1,36:0,45:2,48:1,54:0,75:2,84:1,105:2,126:2}
    if c==54:
        trit.update({54:2,126:0})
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
    for i,j,k,l in product(range(5),range(3),range(2),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,8)) for a in range(gcd(b,3)))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==4),(3,j==2),(5,k),(7,l)] if v)
        fee+=w*price(r,bonus)

    return fee



def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert beta==F(22,25) and TAIL_ERR==F('.002108') and beta>(1-beta)*F('7.33')
    for n in (60,70,80):
        q=F(61,84)-F(1,n)-F(1,75)
        for cap in (833,995):
            assert check([],cap,q,(n,75))<=q
        for m in (60,70,72,80,84,90,96,100,105,120,126):
            if m!=n:
                verify((n,m))
        for h in (1,3):
            verify((n,),((72,h),))
            verify((n,75),((96,h),),bound=F('.69515'))
        verify((n,),odd=(126,))
        verify((n,),((84,1),))
        verify((n,75),((84,3),),bound=F('.69515'))
        assert F('.69515')+F(1,75)-F('9.95')/3150<T
        for L in (1200,):
            assert q+F(1,75)-F('9.95')/L<T
        for x,y in ((84,54),(84,126),(84,72),(72,54),(72,126),(54,126)):
            assert lcm(x,y)*100<995*max(x,y)
            assert q+F(1,75)-F('9.95')*(F(1,lcm(75,x))+F(1,lcm(75,y)))<T
        for c in (54,126):
            upper=q+F(1,75)-F('8.33')/lcm(75,c)+(1-F(833,995))/n
            lower=min(1-(beta*B_EXCESS+TAIL_ERR+projection(n,h,c))/(1-beta) for h in (0,2))
            print(n,c,float(upper),float(lower),flush=True)
            assert upper<lower
    print('All checks passed')

if __name__=='__main__':
    main()
