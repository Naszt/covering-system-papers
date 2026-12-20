"""Five-coordinate constraints after odd30_thirty_two. Uses joint88 prices."""
from reciprocal_min18_odd30_twenty_two import check, F, price, B_EXCESS, TAIL_ERR, beta
from math import gcd, prod, lcm
from itertools import product, combinations

q=F(61,84)
p=F('8.33')
upper=q-p/3150
rows=(18,20,24,30,36,40,45,48,50,54,60,70,72,75,80,84,90,96,100,105,
      120,126,140,144,150,160,162,168,180,192,200,210)

def projected(choices,rr,cut=1770):
    fixed=dict.fromkeys(rows,(1,0))
    for n in (18,36,54,72,126,144,162):fixed[n]=(2,0)
    for n in (30,40,50,60,70,80,100,140,160,200):fixed[n]=(2,1)
    fixed.update({20:(4,1),24:(8,0),48:(16,4),96:(16,12),84:(4,2)})
    fixed.update(choices)
    trit={18:0,36:0,54:0,72:0,24:1,48:1,84:1,96:1,45:2,75:2,105:2,126:2}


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
            if max(x,y)<=84:
                threshold=(8 if max(x,y)==72 else 9)*max(x,y)
            elif max(x,y)==126 and min(x,y)<=84:
                threshold=1000
            elif cut and (75 in (x,y) or max(x,y)>84):
                threshold=cut
            else:
                threshold=(9 if cut and max(x,y)!=72 else 8)*max(x,y)
            if L>threshold:q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    depth=5
    for i,j,k,l in product(range(depth+1),range(4),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,2**(depth-1))) for a in range(gcd(b,3)))
        if j==2 and k==0 and (i==1 or (i==2 and l==0)):
            r=max(r,F(1,25)+(F(1,35) if b%7 else 0))
        if k==1 and not j and not l:r=max(r,rr.get(i,0))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==3),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    v=F('.718847')
    assert upper-v<p/1770
    for m in (40,45,60,70,80,160):
        lim=q-F(1,75)-F(1,m)
        assert check([],833,lim,(75,m))<=lim
    assert max(lcm(60,m) for m in (18,24,84,126))<=1770
    # With a fifth residue occupied by one of 45,75,105.
    for m in (40,80):
        for k in (30,50,70,45,75,105):
            assert gcd(m,k)==(5 if k%2 else 10) and lcm(m,k)<=1770
    first=projected({40:(8,3),80:(8,7)},{i:F(1,21) for i in range(4)})
    assert first>F('.72339') and upper-first<p/3360
    assert max(lcm(160,m) for m in (30,50,70,45,75,105))<=3360
    second=projected({40:(8,3),80:(16,7),160:(16,15)},{i:F(1,21) for i in range(5)})
    print(float(first),float(second),float(upper))
    assert second>upper

if __name__=='__main__':
    main()
