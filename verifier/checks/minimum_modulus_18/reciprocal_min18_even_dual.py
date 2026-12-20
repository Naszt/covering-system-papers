"""Joint use of the first two divisor inequalities and actual projection minima.
Projection histogram adapted from reciprocal_min18_with20_prune.py.
"""
from reciprocal_min18_joint14_tail import plans,beta,A,TAIL_ERR
from reciprocal_min18_with20_prune import B_EXCESS
from fractions import Fraction as F
from collections import defaultdict
from math import gcd,prod
from itertools import product
import numpy as np
from scipy.optimize import linprog
def profile(fixed_rows, overlap_pairs=(), max_2pow=None, max_3pow=None, floors=None, *, by_modulus=False):
    """Used only with 2- and 3-parts at most 32 and 27."""
    max_2pow = max_2pow or {}
    max_3pow = max_3pow or {}

    def calc(b):
        R = []
        for h in range(gcd(b, 32)):
            for j in range(gcd(b, 27)):
                q = F(0)
                active = set()
                for n, k, a in fixed_rows:
                    m2 = max_2pow.get(n, gcd(n, 32))
                    m3 = max_3pow.get(n, gcd(n, 27))
                    if gcd(b, n, 32) > m2:
                        continue
                    if gcd(b, n, 27) > m3:
                        continue
                    if gcd(b, n, 35) > 1:
                        continue
                    if (k - h) % gcd(b, m2) or (a - j) % gcd(b, m3):
                        continue
                    q += F(gcd(b, n), n)
                    active.add(n)
                for n1, n2, L in overlap_pairs:
                    if n1 in active and n2 in active:
                        q -= F(gcd(b, L), L)
                R.append(max(F(0), q))
        return min(R)

    fee=defaultdict(F)
    T = (5, 3, 2, 1)
    ps = (2, 3, 5, 7)
    for v in product(*(range(t + 1) for t in T)):
        b = prod(p**i for p, i in zip(ps, v))
        w = prod(F(p, p - 1) if i == j else F(1) for p, i, j in zip(ps, v, T)) / b
        r = calc(b)
        if b == 1:
            r = F('.7059')
        if b == 2:
            r = F('.4118')
        if floors:r=max(r,floors.get(b,0))
        bonus = sum(F(1, p) for p in (3, 5, 7) if all(b % q for q in ps if q < p))
        if by_modulus:fee[b]=(r,bonus,w)
        else:fee[r,bonus]+=w
    return fee




from functools import lru_cache
@lru_cache(None)
def terms(old=False):
    if old:
        from reciprocal_min18_tail import plans as use_plans,beta as use_beta
    else:
        use_plans,use_beta=plans,beta
    assert sum(t for t,_,_ in use_plans)==10**8
    ps=[11,13,17,19,23,29,31,37]
    out=[]
    for J in range(1,256):
        cc=dd=hh=F(0)
        for t,gg,oo in use_plans:
            V=L=F(t,10**8)
            for i in map(int,oo):
                p=ps[i]
                g=int(gg[i])
                assert 0<=g<=2
                y=F(p-1,p-1-g)
                if J>>i&1:
                    V*=y
                    cut=L*y
                    L*=y*F(p-1,p)
                    c=V-cut*(0,1,F(3,2))[g]/A
                    d=V-cut*min(1,g)
                    k=cut*(g==2)/A
                else:L*=1-y/p
            cc+=c;dd+=d;hh+=k
        assert dd>=0 and hh>=0
        if cc<=use_beta:continue
        den=prod(p-1 for i,p in enumerate(ps) if J>>i&1)
        out.append((cc-use_beta,dd,hh,den))
    return out

def line(pr,u=.28,old=False):
    if old:
        from reciprocal_min18_tail import beta as use_beta
        tail=F('.001128370')
    else:
        use_beta,tail=beta,TAIL_ERR
    assert sum(pr.values())==A
    q,h,w=np.array([[float(x),float(y),float(t)] for (x,y),t in pr.items()]).T
    slope=cost=F(0)
    n=len(w)
    mat=np.vstack([np.column_stack((q-1/float(A),q-(1.5+h)/float(A),-np.eye(n))),np.r_[1,1,np.zeros(n)]])
    for e,d,g,den in terms(old):
        costs=float(e)-float(d)*q-float(g)*h
        sol=linprog(np.r_[u,2*u,w],A_ub=mat,b_ub=np.r_[-costs,float(d)])
        assert sol.success
        x=min(d,max(F(0),F(int(sol.x[0]*10**10),10**10)))
        y=min(d-x,max(F(0),F(int(sol.x[1]*10**10),10**10)))
        assert x>=0 and y>=0 and x+y<=d
        slope+=(x+2*y)/den
        cost+=sum(weight*max(0,e-g*z-(d-x-y)*r-(x+y*(F(3,2)+z))/A)
                  for (r,z),weight in pr.items())/den
    scale=1-use_beta-slope
    assert scale>0
    return 1-(use_beta*B_EXCESS+tail+cost)/scale,use_beta/scale

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    rows=[(18,0,0),(20,1,0),(24,0,1),(28,3,0),(30,0,2),(36,0,0)]
    v,k=line(profile(rows,(),{36:2},{36:1}))
    print(float(v),float(k))
    assert v>F('.71839') and k>F('7.80')
