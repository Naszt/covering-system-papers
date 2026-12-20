"""D3 normal branch. Requires reciprocal_min18_joint88_support_tail.py.
Projection adapted from d3_exact_depth and d3_no32_repair.
"""
from reciprocal_min18_d3_normal224 import low
from reciprocal_min18_d3_normal224 import extra,strong
from reciprocal_min18_d3_normal import *
from reciprocal_min18_d3_exact_depth import check,fixed
from functools import lru_cache
@lru_cache(None)
def verify(ms,v):
    z=check(fixed,833,v,ms)
    assert z<=v,(ms,float(z),float(v))
def cap(ms,v):
    verify(tuple(sorted(ms)),F(v))
ns=(108,120,126,144,162,168,180,192,210,216)
def verify_main(n):
    u=U-F(1,n)
    cap((n,),u)
    for m in sorted(strong-{n}):cap((n,m),u-F(1,m))
    for m,z in [(45,'.731446'),(75,'.733944'),(105,'.733126'),(80,'.7256')]:
        cap((n,m),F(z)-F(1,n))
    print('main',n,flush=True)

boost=F('.0034')
def single(j):
    ms=(j,)
    def r(rows,t={},choices=None):
        return boost+min(low(rows,ms,t=t,ab=choices,alt=a) for a in range(1+(j==112)))
    assert r(())>F('.72494')
    for n in ns[3:]:
        cap((j,n),F('.72848'))
        for m,z in [(45,'.72058'),(75,'.72423'),(126,'.72423')]:
            cap((j,n,m),z)
    assert U-F(1,216)-F(1,120)<F('.72494')
    for m,q,x in [(45,'.72058',F(1,720)),(75,'.72423',F(1,1050)+F(1,1200))]:
        h=sum(F(1,lcm(m,k)) for k in (32,64,112) if k!=j)
        assert F(q)+F(1,m)-p*(h+x)<F('.72494')
    z=r((45,75,108,120,126),{45:1,75:1},pairs)
    print('single',j,float(z),flush=True)
    assert z>F('.72848')

from reciprocal_min18_odd30_twenty_two import price,beta,B_EXCESS,TAIL_ERR
from math import prod,gcd
from itertools import combinations,product
def calc(omit,a,b,keep224,no64=False,take128=False,without112=None,ordinary=False):
    rows=[m for m in (18,20,24,30,32,36,40,42,48,54,60,64,112)+targets+extra+((224,) if keep224 else ()) if m!=omit]
    if no64:rows.remove(64)
    if without112:rows.remove(112)
    if take128:rows.append(128)
    fx={m:(1,0) for m in rows}
    for m in (18,30,36,42,54,72,108):fx[m]=(2,0)
    fx.update({**full,20:(4,1),24:(8,3),48:(8,3),40:(8,1),80:(8,5),64:(64,23),224:(32,15)})
    if no64:fx.update({96:(2,1),128:(32,23)})
    if take128 and not no64:fx[128]=(64,55)
    if without112:fx.update(without112)
    if omit in (45,105):fx[80]=(4,1)
    tr={**pos,18:0,30:1,42:2,36:0,54:0,24:a,48:b,72:0,108:0,45:1,75:1,105:1}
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
            if not ordinary and (x in strong or y in strong):limit=2600
            if L>limit:v-=F(gcd(s,L),L)
        return max(F(0),v)
    fee=F(0)
    for i,j,k,l in product(range(8),range(5),range(3),range(2)):
        s=2**i*3**j*5**k*7**l
        r=min(val(s,h,w) for h in range(gcd(s,64)) for w in range(gcd(s,3)))
        if s==1:r=F('.7059')
        if s==2:r=F('.4118')
        if s==18 or s==54 and omit not in (108,162):r=max(r,F(1,5))
        if s==36:r=max(r,F(1,7))
        if omit not in (45,105) and s in (20,40):r=max(r,F(1,21))
        bonus=sum(F(1,p) for p in (3,5,7) if all(s%q for q in (2,3,5,7) if q<p))
        w=F(1,s)*prod(F(p,p-1) for p,v in [(2,i==7),(3,j==4),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)
    return 1+boost-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)

def joined(n):
    L=F('.72719')
    u=U-F(1,n)
    assert u-F(1,126)<L
    def bound(rows,t):
        return boost+low(tuple(m for m in rows if m!=n),t=t,ab=pairs)
    for m,q,x in [(45,'.731446',F(1,720)),(75,'.733944',F(1,1050)+F(1,1200))]:
        h=sum(F(1,lcm(m,k)) for k in (32,64,112))
        upper=F(q)-F(1,n)
        assert upper<L and upper+F(1,m)-p*(h+x)<L
        if m==45:
            L=bound((45,108,120,126),{45:1})
            assert L>F('.72888')
            if n>=144:assert L>F('.72962')
            if L>u:
                print(n,'45',float(L),flush=True)
                return
    L=bound((45,75,108,120,126),{45:1,75:1})
    assert u-L<min(p/2600,F(1,216))
    for m,q,x in [(80,'.7256',F(1,1200)),(105,'.733126',F(1,3360)+F(1,6720)+F(1,1680))]:
        assert F(q)-F(1,n)<L and F(q)-F(1,n)+F(1,m)-p*x<L
    print(n,'75',float(L),flush=True)
    for keep in (False,True):
        limit=u if keep else F('.735396')-F(1,n)
        if not keep:cap((224,n),limit)
        if limit<L:continue
        r=min(calc(n,a,b,keep) for a,b in pairs)
        print(n,keep,float(r),float(limit),flush=True)
        assert r>limit

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    assert TAIL_ERR-F('.002247912')>=boost*(1-beta)
    assert boost+low(())>F('.72719')
    test('.71864',odd=(162,))
    for n in ns:verify_main(n)
    for j in (112,64):single(j)
    for n in ns:joined(n)
