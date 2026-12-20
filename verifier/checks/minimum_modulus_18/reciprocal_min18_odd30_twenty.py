"""Odd 30 and missing 42: two projections and one mod-16 refinement.
Based on reciprocal_min18_odd30_need75.py and the original capacity verifier.
"""
from reciprocal_min18_miss42_odd30 import check, verify, T
from reciprocal_min18_p_projection88 import beta, prices
from reciprocal_min18_with20_prune import B_EXCESS, TAIL_ERR
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
price=prices()

def projection(a,b,c,d,e,f,g,keep,cut=900,deep=False,odd72=False):
    # Retain only these binary depths and ternary first digits.
    fixed={18:(2,0),20:(4,1),24:(8,0),30:(2,1),36:(2,0),40:(2,1),
           45:(1,0),48:((8,4) if b==0 else (4,2) if b==2 else (2,0)),50:(2,1),54:(2,0),60:(1,0),70:(2,1),
           72:(2,0),75:(1,0),80:(2,1),84:(4,2),90:(1,0),96:(2,0),100:(2,1),
           105:(1,0),120:(1,0),126:(2,0)}
    for m in (90,96,100,105,120,126):
        if m not in keep:del fixed[m]
    fixed[84]=(4,2) if g==1 else (2,0) if g==2 else (4,3)
    for m in keep:
        if m>=140:fixed[m]=(2,1) if m==140 else (1,0)
    if odd72:fixed[72]=(4,3)
    rows=sorted(fixed)
    trit={72:0,18:0,24:1,36:0,45:2,48:1,54:0,75:2,84:g,105:2,126:2}
    trit.update({36:a,48:1 if b!=3 else 2,54:c,126:d,72:e,45:f})
    if g==3:del trit[84]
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
            if L>((624 if max(x,y)==72 else 9*max(x,y)) if max(x,y)<=84 and 75 not in (x,y) else cut):q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    for i,j,k,l in product(range(depth+1),range(3),range(2),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,2**(depth-1))) for a in range(gcd(b,3)))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==2),(5,k),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)


def cases(ds):
 for a,b,c,d,e,f,g in product([0,1],[0,2,3],[0,2],ds,[0,1,2],[0,2],[1,2,3]):
    if (a==1 or g==1) and (b==2 or (b==0 and e==1)):continue
    if g==1 and a==1:continue
    if (a==0)+(c==0)+(d==0)+(f==0)>2:continue
    if (c==0)+(d==0)+(e==0)+(f==0)>2:continue
    hit=[m for m,t in [(54,c),(72,e),(48,2 if b==3 else 1),(84,g),(126,d)] if t==2]
    H=sum((F(1,lcm(75,m)) for m in hit),F(0))
    for x,y in combinations(hit,2):
        assert lcm(x,y)<=(1260 if y==126 else 9*max(x,y))
    if H>F('.00109'):continue
    yield (a,b,c,d,e,f,g),H

targets=(90,96,100,105)
extra={90,96,100,105,120,126,140,144,150}
v0=F('.71006')
Q=lambda n:F(61,84)-F(1,n)

def capacity(n):
    q=Q(n)
    verify((n,75),bound=q-F(1,75))
    for h in (1,3):
        verify((n,),((72,h),))
    for m in extra.union({75})-{n}:
        lim=q-F(1,m)
        assert check([],833,lim,(n,m))<=lim
    verify((n,),odd=(126,))
    if n!=96:
        for h in (1,3):
            assert check([(96,1,h)],833,v0,(n,))<=v0
    lim=q-F(1,75)-F('.0043')
    assert check([(84,5,3)],833,lim,(n,75))<=lim
    print('Capacity verified',n,flush=True)

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert beta==F(22,25) and TAIL_ERR==F('.002108') and beta>(1-beta)*F('7.33')
    for n in targets:
        capacity(n)
    assert Q(105)-F('9.95')*F('.00109')<T
    base=[projection(*t,()) for t,H in cases([-1])]
    print('Base',len(base),float(min(base)),flush=True)
    assert min(base)>v0 and Q(105)-v0<min(F(1,150),F('8.33')/1260)
    for n in targets:
        results=[]
        for t,H in cases([0,2]):
            up=Q(n)-F('8.33')*H-(F('.0043') if t[-1]==3 else 0)
            lo=projection(*t,extra-{n},1260)
            if up>=lo:
                assert n==105 and t==(0,0,0,2,0,2,1)
                assert lo>F('.71373')>Q(n)-F('8.33')/2400
                lo=projection(*t,extra-{n},1260,True)
                assert lo>F('.71430')
            results.append((lo-up,t,lo,up))
        gap,t,lo,up=min(results)
        print(n,len(results),t,float(lo),float(up),float(gap),flush=True)
        bound=1/(F('8.33')*n)
        assert F('9.95')*bound>=F('8.33')*bound==F(1,n)
        assert gap>F('.00025')

if __name__=='__main__':
    main()
