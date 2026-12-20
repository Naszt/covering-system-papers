"""Odd 30, no 42: second five-coordinate test. Run after odd30_five."""
from reciprocal_min18_odd30_twenty_two import check, F, price, B_EXCESS, TAIL_ERR, beta
from math import gcd, prod, lcm
from itertools import product, combinations

q=F(61,84)
p=F('8.33')
upper=q-p/3150
rows=(18,20,24,30,36,40,45,48,50,54,60,70,72,75,80,84,90,96,100,105,
      120,126,140,144,150,160,162,168,180,192,200,210)

ext=(108,135,216,225,240,250,252,270,280,288,294,300,315,320,324,336,350,360,375,378,384,400,405,420,432,450)
rows+=ext
def projected(choices,rr,cut=3800,wide=False):
    fixed=dict.fromkeys(rows,(1,0))
    for n in (18,36,54,72,126,144,162,108,216):fixed[n]=(2,0)
    for n in (30,40,50,60,70,80,100,120,140,160,200,250,280,320,350,400):fixed[n]=(2,1)
    fixed.update({20:(4,1),24:(8,0),48:(16,4),96:(16,12),84:(4,2)})
    if wide:fixed.update({96:(32,12),192:(32,28)})
    fixed.update(choices)
    trit={108:0,144:0,162:0,216:0,18:0,36:0,54:0,72:0,24:1,48:1,84:1,96:1,45:2,75:2,105:2,126:2}


    if wide:trit[192]=1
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
    depth=6 if wide else 5
    for i,j,k,l in product(range(depth+1),range(5),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,2**(depth-1))) for a in range(gcd(b,3)))
        if k==0 and j in (2,3) and (i==1 or (l==0 and (i==2 or i==3 and j==2))):
            r=max(r,F(1,25)+(F(1,35) if b%7 else 0))
        if k==1 and not j and not l:r=max(r,rr.get(i,0))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==4),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    from reciprocal_min18_odd30_five import projected as small
    v=F('.72137')
    for h in (1,3):
        r=small({40:(4,h)},{1:F(4,21)})
        print('40 in E',h,float(r),flush=True)
        assert r>v
    assert small({40:(4,3)},{1:F(1,8)})>v
    assert small({40:(8,3),80:(8,7)},{})>v
    assert upper-v<min(F(1,450),p/3800)
    for m in ext+(120,):
        lim=q-F(1,75)-F(1,m)
        assert check([],833,lim,(75,m))<=lim,m
    for m in (108,192,216):
        for h in (1,3):
            lim=v+p/3150-F(1,75)
            assert check([(m,1,h)],833,lim,(75,))<=lim
    for m in (108,144,162,192,216):
        hits=F(1,lcm(m,75))+F(1,lcm(m,105))-F(1,lcm(m,75,126))
        assert upper-p*hits<v
    assert max(lcm(120,m) for m in (18,24,84,126))<=3800
    for h in (1,3):
        lo=projected({40:(4,h)},{1:F(4,21)})
        print('40 in E refined',h,float(lo),flush=True)
        assert lo>upper
    lo=projected({40:(4,3)},{1:F(1,8)})
    print('80 in E refined',float(lo),flush=True)
    assert lo>upper
    pos={40:(8,3),80:(8,7)}
    lo=projected(pos,{})
    print('No E up to 80',float(lo),flush=True)
    assert upper-lo<p/11000
    for m in (160,320):
        assert max(lcm(m,t) for t in (30,50,70))<=11000
        test=projected(pos,{1:F(10,m)},11000)
        print(m,'in E',float(test),flush=True)
        assert test>upper
        if m==160:pos.update({80:(16,7),160:(16,15)})
        else:pos.update({160:(32,15),320:(32,31)})
    last=projected(pos,{},11000,True)
    print('Last',float(last),float(upper))
    assert last>upper

if __name__=='__main__':
    main()
