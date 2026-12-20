"""Close the odd-24 split with 32,48 equal modulo 8. Run after d3_exact_depth."""
from reciprocal_min18_d3_exact_depth import F, fixed, check, price, beta, TAIL_ERR, B_EXCESS
from itertools import combinations, product
from math import gcd, lcm, prod
base=(18,20,24,30,32,36,40,42,45,48,54,60,64,72,75,80,84,90,96,100,105,108,120,126,144,162,168,180,192,210,216,240,252,270,288,294)
def bound(a,b,c,t,extra=(),cut=2550):
    rows=base+extra
    fx=dict.fromkeys(rows,(1,0))
    for m in [18,30,36,42,54,84,90,108,126,162]:fx[m]=(2,0)
    fx.update({20:(4,1),24:(8,3),32:(32,7),40:(8,1) if c==1 else (4,1),48:(16,15),64:(32,23),72:(2,0) if t==0 else (8,3),80:(8,5) if c==1 else (4,1),96:(2,1),100:(4,1)})
    if extra:fx.update({64:(64,23),128:(64,55)})
    tri={18:0,24:a,30:1,36:0,42:2,45:1,48:b,54:0,72:0 if t==0 else 2-a,75:1,84:2,90:1,105:c,108:0,126:2,162:0}
    def val(n,h,j):
        active=[]
        for m in rows:
            d=gcd(m,n)
            if d%5==0 or d%7==0:continue
            if (d&-d)>fx[m][0] or (fx[m][1]-h)%(d&-d):continue
            if d%3==0 and (d%9==0 or tri.get(m)!=j):continue
            active.append(m)
        v=sum((F(gcd(n,m),m) for m in active),F(0))
        for x,y in combinations(active,2):
            if (fx[x][1]-fx[y][1])%min(fx[x][0],fx[y][0]):continue
            if x in tri and y in tri and tri[x]!=tri[y]:continue
            L=lcm(x,y)
            if L>(cut if any(m>=72 and m not in (75,105) for m in (x,y)) and 128 not in (x,y) else 8*max(x,y)):
                v-=F(gcd(n,L),L)
        return max(F(0),v)
    fee=F(0)
    for i,j,k,l in product(range(8),range(5),range(3),range(2)):
        n=2**i*3**j*5**k*7**l
        r=min(val(n,h,w) for h in range(gcd(n,64)) for w in range(gcd(n,3)))
        if n==1:r=F('.7059')
        if n==2:r=F('.4118')
        if n==18 or t==0 and n==54:r=max(r,F(1,5))
        if t==0 and n==36:r=max(r,F(1,7))
        if c==1 and n in (20,40):r=max(r,F(1,21))
        bonus=sum(F(1,p) for p in (3,5,7) if all(n%q for q in (2,3,5,7) if q<p))
        w=F(1,n)*prod(F(p,p-1) for p,v in [(2,i==7),(3,j==4),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)
    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)
def shapes():
    return [s for s in product((0,2),(0,2),(1,2),(0,1)) if not (s[2]==2 and (s[0]==2 or s[3]==1))]

def main():
    if not __debug__:raise RuntimeError
    p=F('8.33')
    u=F('.72966')
    assert u-F('.7264')<min(F(1,294),p/2550)
    def test(lim,ms,fx=()):
        assert check(fixed+list(fx),833,lim,(112,224)+ms)<=lim,(lim,ms,fx)
    def conflict(x,y,guards):
        for m in (x,y):
            assert F(1,lcm(m,18))+F(1,lcm(m,30))>1/(p*m)
            assert max(lcm(m,n) for n in guards)<p*m
        assert lcm(x,y)<p*max(x,y)
    conflict(128,448,(20,24,32,48,64))
    for m in base:
        if m>=72 and m not in (75,105):
            for z in (128,448):test(u-F(1,m),(m,z))
    assert max(lcm(72,m) for m in (75,105))<=2550
    def stage(extra,cut):
        a=[(bound(*s,extra=extra,cut=cut),s) for s in shapes()]
        print(len(a),float(min(a)[0]),min(a)[1],flush=True)
        return min(a)[0]
    lo=stage((),2550)
    assert lo>F('.72856')
    test(lo0:=F('.72815'),(128,))
    assert lo>lo0
    for h in (0,2):test(F('.72856'),(),[(448,4,h)])
    test(u,(448,))
    assert u+F(1,448)-p/2240<lo
    assert u-lo<p/5700
    lo=stage((128,),5700)
    assert lo>F('.72917')
    for z in (256,896):test(F('.729085'),(448,z))
    conflict(256,896,(20,24,32,48,64,128))
    print('All split cases excluded')
if __name__=='__main__':
    main()
