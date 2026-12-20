"""Joint plans, calibrated on the full objective. Based on odd30_twenty
and the prices() formula in reciprocal_min18_p_projection88.py.
First verify reciprocal_min18_joint88_tail.py for TAIL_ERR.
"""
from reciprocal_min18_miss42_odd30 import check
from reciprocal_min18_joint88_tail import plans, beta, A
from reciprocal_min18_with20_prune import B_EXCESS
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
from functools import lru_cache
TAIL_ERR=F('.002656')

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

def projection(a,b,c,d,e,f,g,keep,cut=0,deep=False,stage=0):
    # Retain only these binary depths and ternary first digits.
    fixed={18:(2,0),20:(4,1),24:(8,0),30:(2,1),36:(2,0),40:(2,1),
           45:(1,0),48:((8,4) if b==0 else (4,2) if b==2 else (2,0)),50:(2,1),54:(2,0),60:(1,0),70:(2,1),
           72:(2,0),75:(1,0),80:(2,1),84:(4,2),90:(1,0),96:(2,0),100:(2,1),
           105:(1,0),120:(1,0),126:(2,0)}
    if not cut:
        fixed[96]=fixed[100]=(1,0)
    for m in (90,96,100,105,120,126):
        if m not in keep:del fixed[m]
    fixed[84]=(4,2) if g==1 else (2,0) if g==2 else (4,3)
    for m in keep:
        if m>=140:fixed[m]=(2,1) if m in (140,160,200,250) else (1,0)
    rows=sorted(fixed)
    trit={72:0,18:0,24:1,36:0,45:2,48:1,54:0,75:2,84:g,105:2,126:2}
    trit.update({36:a,48:1 if b!=3 else 2,54:c,126:d,72:e,45:f})
    if g==3:del trit[84]
    if stage==3:
        trit[96]=2
    if stage==2:
        fixed[168]=(4,2) if b==0 else (2,0)
        trit[168]=1
    depth=4
    if deep:
        fixed[48],fixed[96]=(16,4),(16,12)
        trit[96]=1
        depth=5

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
            if stage==4 and max(x,y)<=84:
                threshold=(8 if max(x,y)==72 else 9)*max(x,y)
            elif stage in (1,2,4) and max(x,y)==126 and min(x,y)<=84:
                threshold=1000
            elif cut and (75 in (x,y) or max(x,y)>84):
                threshold=cut
            else:
                threshold=(9 if cut and max(x,y)!=72 else 8)*max(x,y)
            if L>threshold:q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    for i,j,k,l in product(range(depth+1),range(4),range(2),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,2**(depth-1))) for a in range(gcd(b,3)))
        if j==2 and k==0 and (((deep or stage==3) and (i==1 or (i==2 and l==0))) or (stage==2 and i==1)):
            r=max(r,F(1,25)+(F(1,35) if b%7 else 0))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==3),(5,k),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)



def cand():
 for a,b,c,d,e,f,g in product([0,1,2],[0,2,3],[0,2],[-1],[0,1,2],[0,2],[1,2,3]):
    if (a==1 or g==1) and (b==2 or (b==0 and e==1)):continue
    if g==1 and a==1:continue
    if (a==0)+(c==0)+(d==0)+(f==0)>2:continue
    if (c==0)+(d==0)+(e==0)+(f==0)>2:continue
    yield a,b,c,d,e,f,g
def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sum(t for t,_,_ in plans)==10**8 and beta==F(22,25)
    assert beta>(1-beta)*F('7.33')
    base=(90,96,100,105)
    v=F('.71489')
    vals=[projection(*t,base) for t in cand()]
    print('Twenty rows',len(vals),float(min(vals)),flush=True)
    assert min(vals)>v
    for n in (120,126):
        q=F(61,84)-F(1,n)
        assert q-v<min(F(1,280),F('8.33')/2400)
        keep=base+((126,) if n==120 else (120,140,144,150,160,162,168,180,192,200,210,216,225,240,250,252,270,280))
        for m in (75,)+keep:
            lim=q-F(1,m)
            assert check([],833,lim,(n,m))<=lim
        for h in (1,3):
            assert check([(96,1,h)],833,v,(n,))<=v
        lim=q-F('.0043')-F(1,75)
        assert check([(84,5,3)],833,lim,(n,75))<=lim
        assert q-F('.0043')<v
        if n==120:
            lower=projection(0,0,0,2,0,2,1,keep,2400)
            upper=q-F('8.33')/3150
        else:
            lower=projection(0,0,0,-1,0,2,1,keep,2400,True)
            upper=q
        print(n,float(lower),float(upper),flush=True)
        assert lower>upper

if __name__=='__main__':
    main()
