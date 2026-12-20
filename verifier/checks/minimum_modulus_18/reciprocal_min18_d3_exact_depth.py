"""Depth correction for reciprocal_min18_d3_need60 and d3_split48.
Reuses original capacity function only. 32 present is an explicit hypothesis.
"""
from reciprocal_min18_d3_need60 import check

from reciprocal_min18_odd30_twenty_two import F,price,beta,B_EXCESS,TAIL_ERR
from itertools import product,combinations
from math import prod,lcm,gcd
def proj(n,a,b,inc=(),loc={},tr={},aux=0):
    if n:inc=inc+(72,80,84,90,96,100)
    rows=[m for m in [18,20,24,30,32,36,40,42,48,54,60,*inc] if m!=n]
    fixed=dict.fromkeys(rows,(1,0))
    for m in (18,30,36,42,54):fixed[m]=(2,0)
    fixed.update({20:(4,1),24:(8,3),32:(8,7),40:(4,1),48:(8,3),80:(2,1),96:(2,1),100:(4,1)})
    fixed.update(loc)
    trit={18:0,30:1,42:2,36:0,54:0,24:a,48:b}
    trit.update(tr)
    def val(b,h,a):
        active=[]
        for n in rows:
            d=gcd(n,b)
            if d%5==0 or d%7==0: continue
            if (d&-d)>fixed[n][0] or (h-fixed[n][1])%(d&-d):continue
            if d%3==0 and (d%9==0 or trit.get(n)!=a):continue
            active.append(n)
        q=sum((F(gcd(b,n),n) for n in active),F(0))
        for x,y in combinations(active,2):
            L=lcm(x,y)
            if (x%2==0 and y%2==0 and fixed[x][0]>=2 and fixed[y][0]>=2 and (fixed[x][1]-fixed[y][1])%2):continue
            if x in trit and y in trit and trit[x]!=trit[y]:continue
            cap=9 if n and 64 not in (x,y) and 112 not in (x,y) else 8
            if L>cap*max(x,y) or (aux in (x,y) and L>384):q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    depth=6
    for i,j,k,l in product(range(depth+1),range(4),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,32)) for a in range(gcd(b,3)))
        if n==0 and i==1 and j==2 and k==l==0:r=max(r,F(1,5) if tr.get(84)==2 else F(1,7))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==3),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)


fixed=[(48,1,3)]
p=F('8.33')
def test(lim,missing=(),fix=(),odd=()):
    v=F(lim)
    assert check(fixed+list(fix),833,v,missing,odd)<=v,(lim,missing,fix,odd)

def low(inc,loc,tr):
    return min(proj(0,a,b,inc,loc,tr) for a,b in product(range(3),repeat=2))


def first():
    # Same first steps as d3_need60, with the true binary part of gcd.

    if not __debug__:raise RuntimeError('Assertions required')
    T=F('.7059')
    assert check([(48,1,1)],995,T)<=T
    fixed=[(48,1,3)]
    assert check(fixed,995,T,odd=(54,))<=T
    for n,u in [(48,'.71686'),(54,'.71918'),(60,'.72103')]:
        fx=[] if n==48 else fixed
        up=F(u)
        assert check(fx,833,up,(n,))<=up
        for m in (36,54,60,72,80,84,90,96,100):
            if m!=n:
                assert check(fx,995,T,(n,m))<=T
        if n==48:
            assert check(fx,995,T,(48,),(54,))<=T
        trits=[(a,b) for a,b in product(range(3),repeat=2) if a!=b]
        lo=min(proj(n,a,b) for a,b in trits)
        if n!=48:
            split={48:(16,15),32:(16,7)}
            lo=min(lo,min(proj(n,a,b,(),split) for a,b in product(range(3),repeat=2)))
        print(n,'first',float(lo),flush=True)
        if n==48:
            assert lo>up
            continue
        assert lo>F('.7175')
        for m in (64,112):
            assert check(fx,833,F('.7175'),(n,m))<=F('.7175')
            assert F(1,lcm(m,18))+F(1,lcm(m,30))>F(100,833*m)
        loc={32:(32,7),64:(32,23),112:(16,15)}
        assert lcm(112,48)<8*112
        lo=min(proj(n,a,b,(64,112),loc) for a,b in trits)
        print(n,'second',float(lo),flush=True)
        assert lo>up


def main():
    if not __debug__:raise RuntimeError
    first()
    split={32:(16,7),48:(16,15)}
    v=F('.7199')
    assert low((),split,{})>v
    test('.73311',(112,))
    for h in (0,2):test(v,fix=[(112,4,h)])
    assert F('.73311')+F(1,112)-p/336<v
    test(v,(112,72))
    test('.72778',(112,64))
    for h in (0,1,2):test(v,(112,),[(64,0,h)])
    assert F('.72778')+F(1,64)-p/192<v
    full={32:(32,7),48:(16,15),64:(32,23)}
    yes_ms=(112,224)
    no_ms=(112,64)
    tr={84:2,90:1}
    loc={80:(4,1),84:(2,0),90:(2,0),126:(2,0)}
    rows=(72,80,84,90)
    def pre(add):
        return low(add,{**full,**loc},{m:t for m,t in tr.items() if m in add})
    for add,lim,lock in [
        ((64,72),'.72181',(80,84)),
        ((64,72,80,84),'.72275',(90,)),
        (rows+(64,),'.72327',(96,100))]:
        lv=pre(add)
        print('yes',add,float(lv),flush=True)
        assert lv>F(lim)
        for m in lock:test(lim,(112,m))
    test('.72275',(112,),odd=(90,))
    for h in (0,2):test('.72327',(112,),[(100,2,h)])
    assert pre(rows+(64,96,100))>F('.72396')
    test('.73081',yes_ms)
    for h in (0,2):test('.72396',(112,),[(224,4,h)])
    assert F('.73081')+F(1,224)-p/672<F('.72396')
    for m in (120,126,144):test('.72396',yes_ms+(m,))
    test('.72396',yes_ms,odd=(126,))
    tr[126]=2
    yes=F('.72420')
    assert pre(rows+(64,96,100,120,126,144))>yes
    no=F('.72232')
    for m in (72,80,84,90,96,100,120,126):test(v,no_ms+(m,))
    for m in (90,126):test(v,no_ms,odd=(m,))
    for h in (0,2):test(v,no_ms,[(100,2,h)])
    assert low(rows+(96,100,120,126),{**split,**loc},tr)>no
    for m,lim,bound,L in [(64,no,'.71699',480),(224,yes,'.72209',F(2880,7))]:
        test(bound,(112,m,45))
        assert F(bound)+F(1,45)-p/L<lim
    test(no,no_ms+(144,))
    test('.72131',no_ms+(75,))
    for m in (105,162):test(no,no_ms+(m,))
    def estimate(extra,base_loc,aux=0):
        return min(proj(0,a,b,rows+(45,96,100,120,126,144)+extra,
                        {**base_loc,**loc},{**tr,45:1,75:1},aux)
                   for a,b in product((0,2),repeat=2))
    vy=estimate((64,),full)
    print('45',float(vy),flush=True)
    assert vy>F('.72565')
    test('.72558',yes_ms+(75,))
    for lim,bound in [(no,'.72131'),(F('.72565'),'.72558')]:
        assert F(bound)+F(1,75)-p*(F(1,1050)+F(1,2100)+F(1,2400))<lim
    for z in (105,210,162):
        for m in (128,448):test('.72565',yes_ms+(z,m))
    for m in (168,180,192):
        for x in (128,448):test('.72565',yes_ms+(m,x))
    test('.72565',yes_ms,odd=(162,))
    assert estimate((75,105,162),split)>F('.72424')
    for m in (168,180,192,210):test('.72424',no_ms+(m,))
    test('.72424',no_ms,odd=(162,))
    for m,q in [(128,'.72512'),(224,'.72549')]:
        test(q,no_ms+(m,))
        assert F(q)+F(1,m)-p/(896 if m==128 else 672)<F('.72424')
    for h in (0,1,2):test('.72424',no_ms,[(224,4,h)])
    test('.72424',no_ms+(128,224))
    for m,bound in [(128,'.72549'),(224,'.72512')]:
        lv=estimate((75,105,162,168,180,192,210,m),{32:(32,7),48:(16,15),m:(32,23)},m)
        print('no64',m,float(lv),flush=True)
        assert lv>F(bound)
    for m in (108,216):
        for x in (128,448):test('.72565',yes_ms+(m,x))
    for m in (128,448):test('.72966',yes_ms+(m,))
    for x in (128,448):
        assert F(1,lcm(x,18))+F(1,lcm(x,30))>1/(p*x)
        for y in (20,24,32,48,64):
            assert lcm(x,y)<p*x
    assert lcm(128,448)<p*448
    allrows=rows+(45,64,75,96,100,105,108,120,126,144,162,168,180,192,210,216)
    last=min(proj(0,a,b,allrows,{**full,**loc,108:(2,0),162:(2,0),60:(4,1) if h else (2,0)},
                  {**tr,108:0,162:0,45:1,75:1,**({} if h else {60:1})})
             for a,b,h in product((0,2),(0,2),(0,1)))
    print('Last projection',float(last))
    assert last>F('.7264')
    print('All checks passed')

if __name__=='__main__':
    main()
