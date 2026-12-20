"""D3 final projection; first run reciprocal_min18_joint14_tail.py.
Price routine adapted from reciprocal_min18_odd30_twenty_two.
"""
from reciprocal_min18_d3_normal224 import extra
from reciprocal_min18_d3_normal import *
from reciprocal_min18_joint14_tail import beta,A,plans,TAIL_ERR
from reciprocal_min18_with20_prune import B_EXCESS
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
from functools import lru_cache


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

price=prices()


def calc(a,b,inc):
    rows=[m for m in (18,20,24,30,32,36,40,42,48,54,60,64,112)+targets+extra+inc]
    fx={m:(1,0) for m in rows}
    for m in (18,30,36,42,54,72,108):fx[m]=(2,0)
    fx.update({**full,20:(4,1),24:(8,3),48:(16,3),96:(16,11),40:(8,1),80:(8,5),64:(64,23),128:(64,55),224:(32,15)})
    if 160 in rows:fx.update({80:(16,5),160:(16,13)})
    tr={96:b,**pos,18:0,30:1,42:2,36:0,54:0,24:a,48:b,72:0,108:0,45:1,75:1,105:1}
    def val(s,h,j):
        active=[]
        for m in rows:
            d=gcd(m,s)
            if d%5==0 or d%7==0:continue
            if (d&-d)>fx[m][0] or (fx[m][1]-h)%(d&-d):continue
            if d%3==0 and (d%9==0 or tr.get(m)!=j):continue
            active.append(m)
        v=sum((F(gcd(s,m),m) for m in active),F(0))
        for x,y in combinations(active,2):
            if (fx[x][1]-fx[y][1])%min(fx[x][0],fx[y][0]):continue
            if x in tr and y in tr and tr[x]!=tr[y]:continue
            L=lcm(x,y)
            limit=8*max(x,y)
            if 80 in (x,y):limit=1200
            if L>limit:v-=F(gcd(s,L),L)
        return max(F(0),v)
    fee=F(0)
    for i,j,k,l in product(range(8),range(5),range(3),range(2)):
        s=2**i*3**j*5**k*7**l
        r=min(val(s,h,w) for h in range(gcd(s,64)) for w in range(gcd(s,3)))
        if s==1:r=F('.7059')
        if s==2:r=F('.46886')
        if s==15:r=max(r,F(17,100))
        if s in (18,54):r=max(r,F(1,5))
        if s==36:r=max(r,F(1,7))
        if s in (20,40) or s==80 and 160 in rows:r=max(r,F(1,21))
        bonus=sum(F(1,p) for p in (3,5,7) if all(s%q for q in (2,3,5,7) if q<p))
        w=F(1,s)*prod(F(p,p-1) for p,v in [(2,i==7),(3,j==4),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)
    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)


def run():
    assert sum(t for t,g,o in plans)==10**8
    assert 2*F('.73443')-1==F('.46886')
    assert min(F(1,6)+F(1,12),F(1,8)+F(1,16),
               F(1,7)+F(6,7)*F(3,64),
               F(1,14)+F(1,28)+F(1,42)+F(3,64))>F('.17')
    for missing,upper in [(128,'.735031'),(224,'.735396'),(160,'.731441')]:
        test(upper,(missing,))
    test(U-F(1,96),(96,))
    assert U-p/lcm(45,96)<F('.73443')
    for inc in ((224,),(128,),(128,224),(128,224,160)):
        bounds=[calc(a,b,inc) for a,b in pairs]
        lo=min(bounds)
        print(inc,list(map(float,bounds)),flush=True)
        assert lo>F('.736')
        if 160 in inc:assert lo>U
    assert F(1,lcm(160,18))+F(1,lcm(160,42))>1/(160*p)
    assert F('.731441')+F(1,160)-p/3360<F('.736')
    test(U)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
