"""Prime minimum moduli. Run with Python -B, NumPy and SciPy."""
from pathlib import Path
import sys
from fractions import Fraction as F
from math import prod
from collections import defaultdict
sys.path.insert(0, str(Path(__file__).resolve().parent / "minimum_modulus_18"))
import reciprocal_min18_even_dual as dual
from reciprocal_min18_joint14_tail import TAIL_ERR
from verify_small_moduli import plans, A, beta, parity_gap, early as early11, TAIL_ERR as T11

def seven():
    # alpha_1 and alpha_2 from the total uncovered mass, plus the class modulo 7.
    c=F(3,8)
    last=c
    assert dual.beta==F('.88') and TAIL_ERR==F('.001734949')
    for cutoff,limit in zip(map(F, ('.375001','.37501','.3751','.38','1')),
                            (44338098,44338215,44339252,44343010,44721615)):
        profile=defaultdict(F)
        for b,(r,h,w) in dual.profile([],by_modulus=True).items():
            floor=max(F(1,7) if b%7 else F(0),1-b*cutoff)
            profile[floor,h]+=w
        v,t=dual.line(profile,float(last))
        assert t>=6
        R=dual.B_EXCESS+(v+last-1)/t
        print("7",float(cutoff),float(t),float(R),flush=True)
        assert R>F(limit,10**9)>F('.04433809')
        last=cutoff

def other():
    # The p=19 capacity is independently recomputed by reciprocal_min18_prefix.
    from reciprocal_min18_prefix import check
    check(20,995)
    Q=(11,13,17,19,23,29,31,37)
    ps=Q+(41,43,47,53,59,61,67,71,73,79)
    s=F('.1116294108')
    a=F('.001418979')
    *_,t0,t1=early11(plans,beta)
    r=F('.111')
    assert (1-beta-t0+2*t1)/beta>s and (1-beta-t0)/beta>r
    assert (t1+T11)/beta<a and F('8.95')*s<1
    def price(u):
        return s*min(u,F(1,2))+r*max(0,u-F(1,2))-a
    for j,p in enumerate(ps):
        w=h=k=0
        for t,gg,oo in plans:
            b=F(t,10**8)
            for i in list(map(int,oo))+list(range(8,len(ps))):
                q=ps[i]
                g=int(gg[i]) if i<8 else (3 if q<=47 else 4 if q<=61 else 5)
                y=F(q-1,q-1-g)
                if i==j:
                    w+=F(t,10**8)*y
                    h+=b*y*(g>0)
                    k+=b*y*(g>=2)
                    break
                b*=1-y/q
        assert w>=A*(w-beta)>=0 and w>=h>=k>=0
        cost=w-h+max(0,A*(w-beta)-k)
        slope=s-cost/(beta*p)
        assert slope>0
        def fee(u):
            return 1/F(p)+price(u)-cost*u/(beta*p)
        if p<=13:
            R=min(fee(F(0)),fee(F(1,2)),fee(F(1)))
        else:
            assert r>cost/(beta*p)
            c=1-F(20287,28800) if p==19 else parity_gap(p,F('8.95'))
            R=fee(c)
        print('prime',p,float(cost),float(R),flush=True)
        limits={11:8947054,13:7550409,17:6618654,19:6799480,23:6636909}
        assert R>F(limits.get(p,6751160),10**8)>=F('.06618654')
        if p==17:
            assert c==F(251,1200) and cost<F('1.055118331')
    c=parity_gap(83,F('8.95'))
    assert c==1-F(185580119,483840000) and price(c)>F('.06732092')
    print('83+',float(price(c)))

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    seven()
    other()
