"""Projection obstruction for each of the seven deletion problems."""
from itertools import product
from fractions import Fraction as F
from math import prod
from collections import Counter
import verify_f3_seven_deletions as u
from verify_f3_seven_cubics import t,m,DEG,Part,ROOT,build

from verify_four_degree_bounds import SCALE, histogram_block, power_up, primes, up
from math import ceil
from collections import defaultdict


def start(limit,ds):
    hist={1:SCALE}
    mean=third=1
    for N,h in zip([3]*3+[9]*3,ds):
        m1=F(1,N-1)
        m2=F(N+1,(N-1)**2)
        m3=F(N*N+4*N+1,(N-1)**3)
        b=h+1
        mean*=b+m1
        third*=b**3+3*b*b*m1+3*b*m2+m3
        nh=defaultdict(int)
        for k,v in hist.items():
            for a in range(24):
                if (b+a)*k>=limit:break
                nh[(b+a)*k]+=ceil(v*(F(N-1,N**(a+1)) if a<23 else F(1,N**a)))
        hist=nh
    return {(0,0,d):x for d,x in hist.items()},1,mean,third

def charge(q5,ds):
    # Upper-rounded positive part, in the same units as verify_f3_low_sieve.
    schedule=[(5,q5,109)]+[(e,primes(3,e),t)for e,t in zip(range(6,10),(282,780,2150,6100))]
    limit = max(t for e, m, t in schedule)
    hist, mass, mean, third = start(limit, ds)
    charges = {}
    for e, m, t in schedule:
        N = 3**e
        assert 0 < t < N-1 and e >= 5
        w = F(N-1,N-1-t)
        third = up(third*power_up(1+w*F(7*N*N-2*N+1, (N-1)**3), m))
        for i in range(0, m, 256):
            size = min(m-i, 256)
            growth = (1+w/(N-1))**size
            hist, correction = histogram_block(
                hist, limit, size, N, e, w/N, {(0, 0): SCALE*t})
            hinge = mean*(growth-1)*(N-1)/w - size*t*mass + correction
            assert hinge >= 0
            charges[e] = up(charges.get(e, 0)+hinge*w/(N-1))
            mean = up(mean*growth)
    for e in range(10, 21):
        N = 3**e
        u = F(3, 2)*F(7*N*N-2*N+1, (N-1)**3)
        growth = power_up(1+u, primes(3, e))
        charges[20] = up(charges.get(20, 0)+2*third*(growth-1)/(u*(N-1)**3))
        third = up(third*growth)
    charges[21] = 3*third*F(21**10, 20**11*9**21)/(1-F(22, 21)**10/9)
    return sum(ceil(c*10**8) for c in charges.values())



def compatible(r,fixed):
    for p,v in r.items():
        if p not in fixed:continue
        w=fixed[p].word
        words=[v.word] if v.exit is None else [
            v.word+(2,)*a+(v.exit,) for a in range(m.cap(p,v.word)-len(v.word))]
        if all(w[:len(x)]!=x and x[:len(w)]!=w for x in words):
            return False
    return True


def available(low,fixed):
    # Conditional mass on one removed degree-three cylinder.
    ds=[len(fixed.get(p,ROOT).word) for p in range(6)]
    P=prod(1+h+F(1,3**d-1) for h,d in zip(ds,DEG))
    def weight(exp):
        return F(1,3**sum(max(0,k-h)*d for k,h,d in zip(exp,ds,DEG)))
    P-=sum(weight(exp) for exp in product(*(range(3//d+1) for d in DEG[:6]))
           if sum(k*d for k,d in zip(exp,DEG))<=3)
    for row in low:
        P-=prod(sum(F(1,3**(DEG[p]*max(0,k-ds[p])))
                    for k in range(t.limits(p,v,m.cap)[0],t.limits(p,v,m.cap)[1]+1))
                for p,v in row.items())
    return P


def check():
    rows,targets=build()
    keep,removed=u.remove_seven(rows)
    pools=[m.build_bank(rows,b) for b in targets]
    low=[r for r in keep+m.guards(targets) if max(r)<6]
    t.inspect(low,cutoff=m.cap)
    high=[r for r in keep if max(r)>=6]
    n=len(low)
    depths=(9,16,18,4,4,4)
    states={(1<<(n+7))-1:1}
    for p,d in enumerate(depths):
        nxt=Counter()
        for m1,a in u.atoms(p,low+removed,d).items():
            for m2,b in states.items():
                live=m1&m2
                if live>>n:nxt[live]+=a*b
        states=nxt
    total=3**sum((d*e for d,e in zip(depths,DEG)))
    for i,(fixed,td) in enumerate(zip(removed,[
                 (3,0,3,1,3,1,7,0),(1,0,1,2,1,1,0,1),(0,1,0,0,7,0,1,5),
                 (0,0,0,0,0,0,0,0),(1,1,5,6,0,1,0,0),
                 (0,1,0,1,1,0,0,0),(0,0,0,0,0,0,0,0)],strict=True)):
        bad=[r for r in high if all(p<6 or v==Part((),td[p-6]) for p,v in r.items())
             and compatible(r,fixed)]
        assert not bad
        rr=[next(d for d,f in enumerate(pool[:81]) if all(not compatible(r,fixed) for r in f))
            for pool in pools]
        assert all(d<min(81,len(pool))for d,pool in zip(rr,pools,strict=True))
        mass=F(states[1<<(n+i)]*27,total)
        budget=available(low,fixed)
        count=(15,21,16,22,19,21,16)[i]
        h=[len(fixed.get(p,ROOT).word) for p in range(6)]
        bound=charge(count,h)
        print(i,rr,int(mass*10**8),ceil(budget*10**8),count,bound,flush=True)
        assert int(mass*10**8)>ceil(budget*10**8)+bound


if __name__=='__main__':
    check()
