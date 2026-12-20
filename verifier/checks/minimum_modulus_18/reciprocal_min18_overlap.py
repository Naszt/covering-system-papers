"""Local overlap surcharge at beta=17/20 and the packing attaining 11/15."""
from reciprocal_min18_tail import plans, A
from reciprocal_min18_packing import boxes, primes
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod


beta=F(17,20)
def coefficients():
    # Coefficients from reciprocal_min18_tail.early, before its scalar relaxation.
    C,D=[[F(0)]*256 for _ in range(2)]
    ps=[11,13,17,19,23,29,31,37]
    assert sum(t for t,_,_ in plans)==10**8
    for t,gg,oo in plans:
        g=list(map(int,gg))
        order=list(map(int,oo))
        assert sorted(order)==list(range(8)) and len(g)==8 and min(g)>=0 and max(g)<=7 and t>0
        w=[F(p-1,p-1-h) for p,h in zip(ps,g)]

        theta=F(t,10**8)
        for J in range(256):
            z=theta
            l=theta
            for i in order:
                p,h,y=ps[i],g[i],w[i]
                if J>>i&1:
                    z*=y
                    cut=l*y
                    l*=y*F(p-1,p)
                    H=sum(F(1,j) for j in range(1,h+1))
                    c=z-cut*H/A
                    d=z-cut*min(h,1)
                else:
                    l*=1-y/p
            if J:
                C[J]+=c
                D[J]+=d
    assert min(D)>=0
    return [(C[J]-beta,D[J],F(1,prod(p-1 for i,p in enumerate(ps) if J>>i&1)))
            for J in range(1,256) if C[J]>beta]

def price():
    terms=coefficients()
    assert all(y>=0 for x,y,m in terms)
    def phi(r):
        return sum(m*max(0,x-r*y) for x,y,m in terms)
    return phi

# Atoms: two binary digits; on 3,5 first digit and colour of the
# next nonzero digit; on 7 colour of the first nonzero digit.
def profile():
    cells=tuple(product(('00','01','10','11'),('01','02','11','12','21','22'),
                  tuple(str(i)+str(j) for i in range(5) for j in range(1,5)),tuple('123456')))
    def match(s,w,p):
        if '*' not in s:return w.startswith(s)
        assert s[-2]=='*' and len(s)-2<=len(w)-(p!=2)
        return w.startswith(s[:-2]) and (p==2 or w[-1]==s[-1])
    family=list(boxes())
    def hit(cell):
        return sum(all(match(s,w,p) for s,w,p in zip(row,cell,primes)) for row in family)
    hits=list(map(hit,cells))
    assert max(hits)==1 and F(sum(hits),len(cells))==F(11,15)
    # Once parity is fixed, the second binary digit has no effect.
    assert hits[:720]==hits[720:1440] and hits[1440:2160]==hits[2160:]
    out={}
    for v in product(range(2),range(3),range(3),range(2)):
        count=Counter(tuple(w[:i] for w,i in zip(cell,v)) for cell,h in zip(cells,hits) if h)
        den=len(cells)//prod(6 if p==7 and i else p if i==1 else p*(p-1) if i==2 else 1 for p,i in zip(primes,v))
        assert len(cells)%den==0
        out[v]=F(min(count.values()),den) if len(count)*den==len(cells) else F(0)
    return out

def caps(v):
    return prod(F(1,p**e)*(F(p,p-1) if e==t else 1) for e,t,p in zip(v,(1,2,2,1),primes))

T=(1,2,2,1)
def canonical(v):
    a,b,c,d=v
    return bool((a and (b or c)) or (not a and b and c and (b==2 or d)))

def core(profile,limit=100000):
    total=sum(caps(v)*max(beta,1-r) for v,r in profile.items() if canonical(v))
    pool=[]
    def rec(i,m,ex):
        nonlocal total
        if i==4:
            v=tuple(min(e,t) for e,t in zip(ex,T))
            if canonical(v):
                cost=max(beta,1-profile[v])/m
                if m<18:total-=cost
                else:pool.append((cost,m))
            return
        e=0
        while m<=limit:
            rec(i+1,m,ex+[e])
            e+=1
            m*=primes[i]
    rec(0,1,[])
    pool.sort(key=lambda x:(-x[0],x[1]))
    return total,pool

def certificate():
    r=profile()
    phi=price()
    assert sum(map(caps,r))==A
    assert min(q for v,q in r.items() if not canonical(v))>=F(1,4)
    surcharge=sum(caps(v)*phi(q) for v,q in r.items())
    assert surcharge<F('.004278504')
    assert phi(0)<F('.017977')
    late=F('.00522')  # reciprocal_min18_price85.py
    budget=F(1,25)-surcharge-late
    B=F('.030933078776')
    assert budget/beta>F('.03588411')
    assert budget-beta*B>F('.00420837')
    print('surcharge, lower, distance',float(surcharge),float(budget/beta),float(budget-beta*B))
    total,pool=core(r)
    selected=pool[:435]
    assert selected[-1][0]>F(1,100000)
    rest=total-sum(w for w,m in selected)
    assert rest<F('.004190415')
    assert (budget-rest)/beta>F('.030954')
    assert max(m for w,m in selected)==44800
    print('435 rows',float(rest),float((budget-rest)/beta))
    return sorted(m for w,m in selected)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    rows=certificate()
    import sys
    if '--list' in sys.argv:print(*rows)
