"""Odd 30 and missing 42. Derived from reciprocal_min18_odd30_split36.py.
Binary depth 8 and ternary depth 3 with explicit checks for optional rows.
"""
from reciprocal_min18_miss42_odd30 import check, verify, T
from reciprocal_min18_p_projection88 import beta, prices
from reciprocal_min18_with20_prune import B_EXCESS, TAIL_ERR
from fractions import Fraction as F
from itertools import product, combinations
from math import prod,lcm,gcd
price=prices()

def projection(a,b,c,d,e,f,g,extra=False):
    # Retain only these binary depths and ternary first digits.
    fixed={18:(2,0),20:(4,1),24:(8,0),30:(2,1),36:(2,0),40:(2,1),
           45:(1,0),48:((8,4) if b==0 else (4,2) if b==2 else (2,0)),50:(2,1),54:(2,0),60:(1,0),70:(2,1),
           72:(2,0),75:(1,0),80:(2,1),90:(1,0),96:(2,0),100:(2,1),
           105:(1,0),120:(1,0),126:(2,0)}
    if extra:fixed[168]=(4,2)
    if not g:del fixed[120]
    if d<0:del fixed[126]
    rows=sorted(fixed)
    trit={18:0,24:1,36:a,45:f,48:1 if b!=3 else 2,54:c,72:e,75:2,105:2,126:d,168:1}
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
            if L>1176 or (max(x,y)<120 and L*100>995*max(x,y)):q-=F(gcd(b,L),L)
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




def capacity():
    for m in (60,70,72,75,80,90,96,100,105):
        verify((84,m))
    for h in (1,3):
        for m in (72,96):
            verify((84,),((m,h),))
    verify((84,),odd=(126,))
    verify((84,),((168,1),))
    for m in (120,126,168):
        verify((84,m),bound=F(5,7)-F(1,m))
    verify((84,75),bound=F(5,7)-F(1,75))
    assert F(5,7)-F('9.95')/1176<T
    for missing in ((),(120,),(126,),(120,126),(168,)):
        q=F(5,7)-F(1,75)-sum(F(1,m) for m in missing)
        assert check([],833,q,(84,75)+missing)<=q
    q=F('.69878')
    assert check([(168,5,3)],833,q,(84,75))<=q

def lower(*args):
    return 1-(beta*B_EXCESS+TAIL_ERR+projection(*args))/(1-beta)

def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert beta==F(22,25) and TAIL_ERR==F('.002108') and beta>(1-beta)*F('7.33')
    capacity()
    restore=F(1,84)-F('8.33')/756
    assert 0<restore and F(1,84)<F('9.95')/756
    count=split=0
    gap=F(1)
    for a,b,c,d,e,f,g in product([0,1],[0,2,3],[0,2],[-1,0,2],[0,1,2],[0,2],[0,1]):
        if a==1 and (b==2 or (b==0 and e==1)):continue
        if (a==0)+(c==0)+(d==0)+(f==0)>2:continue
        if (c==0)+(d==0)+(e==0)+(f==0)>2:continue
        hit=[m for m,t in [(54,c),(72,e),(126,d),(48,2 if b==3 else 1)] if t==2]
        assert all(lcm(x,y)<=min(1176,F('9.95')*max(x,y)) for x,y in combinations(hit,2))
        hits=sum((F(1,lcm(75,m)) for m in hit),F(0))
        if F(5,7)-F('9.95')*hits<=T:continue
        count+=1
        args=(a,b,c,d,e,f,g)
        lo=lower(*args)
        up=F(5,7)-F(1-g,120)-F(d<0,126)-F('8.33')*hits+restore
        if up<lo:
            gap=min(gap,lo-up)
            continue
        split+=1
        assert (b,c,d,f,g)==(0,0,2,2,1) and hit==[126]
        odd=F('.69878')+F(1,75)-F('8.33')*hits+restore
        worst=max(up-F(1,168),odd,up-F('8.33')/4200)
        assert worst<lo
        gap=min(gap,lo-worst)
        if a==0:
            stronger=lower(*args,True)
            assert up<stronger
            gap=min(gap,stronger-up)
        print('Split',args,float(up),float(lo))
    assert gap>F('.00009')
    print('Cases',count,'splits',split,'minimum gap',float(gap))

if __name__=='__main__':
    main()
