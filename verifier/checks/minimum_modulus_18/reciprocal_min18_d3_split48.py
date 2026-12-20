"""D3: 48 and 32 together modulo eight. Refinement of d3_need60."""
from reciprocal_min18_d3_need60 import check
from reciprocal_min18_odd30_twenty_two import F,price,beta,B_EXCESS,TAIL_ERR
from itertools import product,combinations
from math import prod,lcm,gcd
def proj(n,a,b,inc=(),loc={},tr={}):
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
            if gcd(d,32)>fixed[n][0] or (h-fixed[n][1])%gcd(d,32):continue
            if d%3==0 and (d%9==0 or trit.get(n)!=a):continue
            active.append(n)
        q=sum((F(gcd(b,n),n) for n in active),F(0))
        for x,y in combinations(active,2):
            L=lcm(x,y)
            if (x%2==0 and y%2==0 and fixed[x][0]>=2 and fixed[y][0]>=2 and (fixed[x][1]-fixed[y][1])%2):continue
            if x in trit and y in trit and trit[x]!=trit[y]:continue
            if L>8*max(x,y):q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    depth=6
    for i,j,k,l in product(range(depth+1),range(4),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,32)) for a in range(gcd(b,3)))
        if i==1 and j==2 and k==l==0:r=max(r,F(1,7))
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

def main():
    if not __debug__:raise RuntimeError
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
    v64=F('.72274')
    assert low((64,72),full,{})>v64
    for m in (80,84,90):test(v64,(112,m))
    test(v64,(112,),odd=(90,))
    tr={84:2,90:1}
    loc={80:(4,1),84:(2,0),90:(2,0),126:(2,0)}
    rows=(72,80,84,90)
    yes=F('.72420')
    assert low(rows+(64,),{**full,**loc},tr)>yes
    test('.73081',(112,224))
    for h in (0,2):test(yes,(112,),[(224,4,h)])
    assert F('.73081')+F(1,224)-p/672<yes
    no=F('.72232')
    for m in (72,80,84,90,96,100,120,126):test(v,(112,64,m))
    for m in (90,126):test(v,(112,64),odd=(m,))
    for h in (0,2):test(v,(112,64),[(100,2,h)])
    assert low(rows+(96,100,120,126),{**split,**loc},tr)>no
    for m,lim,bound,L in [(64,no,'.71699',480),(224,yes,'.72209',F(2880,7))]:
        test(bound,(112,m,45))
        assert F(bound)+F(1,45)-p/L<lim
        for x in (96,100,120,126,144):test(lim,(112,m,x))
        for h in (0,2):test(lim,(112,m),[(100,2,h)])
        test(lim,(112,m),odd=(126,))
    test('.72131',(112,64,75))
    for m in (105,162):test(no,(112,64,m))
    assert F('.72131')+F(1,75)-p*(F(1,1050)+F(1,2100)+F(1,2400))<no
    def estimate(extra,base_loc):
        return min(proj(0,a,b,rows+(45,96,100,120,126,144)+extra,
                        {**base_loc,**loc},{**tr,45:1,75:1,126:2})
                   for a,b in product((0,2),repeat=2))
    assert estimate((64,),full)>F('.72618')
    test('.72558',(112,224,75))
    assert F('.72558')+F(1,75)-p*(F(1,1050)+F(1,2100)+F(1,2400))<F('.72618')
    test('.72618',(112,224,162))
    v_yes=estimate((64,75,162),full)
    v_no=estimate((75,105,162),split)
    print('Projection',float(v_yes),float(v_no),flush=True)
    assert v_yes>F('.72640') and v_no>F('.72424')
    test('.72640',(112,224,105))
    for other,threshold in [(64,'.72424'),(224,'.72640')]:
        for m in (168,180,192,210):
            test(threshold,(112,other,m))
        test(threshold,(112,other),odd=(162,))
    print('Split cases verified')
if __name__=='__main__':
    main()
