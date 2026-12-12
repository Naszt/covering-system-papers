"""Joint capacity of all old low and cubic labels after deleting seven rows."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod,ceil
from verify_f3_seven_projection import (t,m,DEG,ROOT,build,u,compatible,start,
                                         SCALE,histogram_block,primes,power_up,up)
from verify_f3_seven_cubics import banks0,fill7,donors,skeleton


def collect():
    rows,targets=build()
    keep,removed=u.remove_seven(rows)
    low=[r for r in keep+m.guards(targets) if max(r)<6]
    pools=[m.build_bank(rows,b) for b in targets]
    for fixed in removed:
        for f in pools:assert any(all(not compatible(r,fixed) for r in group) for group in f[:81])
    reserved=set()
    for z,pool in enumerate(banks0(),6):
        reserved.update((z,d) for d in range(len(pool)-1,26))
    _,_,modules=donors({})
    mods=[]
    fill7(skeleton()+modules,mods)
    for _,z,added,_,_ in mods:
        for r in added:
            if sum(p>=6 for p in r)>1:reserved.add((z,r[z].exit))
    high=[r for r in keep if max(r)>=6]
    assert all(sum(p>=6 for p in r)==1 or any((p,v.exit) in reserved for p,v in r.items())for r in high)
    groups={p:[r for r in high if p in r and sum(q>=6 for q in r)==1]for p in range(6,14)}
    return low,removed,groups,reserved,high


def histogram(low,removed,rows,reserved,z):
    digits=[d for d in range(26) if (z,d) not in reserved]
    single=[r for r in rows if r[z].exit in digits]
    assert all(not r[z].word for r in single)
    n,m=len(low),len(single)
    depths=(9,16,18,4,4,4)
    events=low+single+removed
    states={(1<<len(events))-1:1}
    for p,d in enumerate(depths):
        nxt=Counter()
        for m1,a in u.atoms(p,events,d).items():
            for m2,b in states.items():
                live=m1&m2
                if live>>(n+m):nxt[live]+=a*b
        states=nxt
    hist=[Counter()for _ in removed]
    for mask,count in states.items():
        if mask&((1<<n)-1):continue
        i=(mask>>(n+m)).bit_length()-1
        assert (mask>>(n+m))==1<<i
        forbidden={r[z].exit for j,r in enumerate(single,n) if (mask>>j)&1}
        hist[i][len(digits)-len(forbidden)]+=count
    return hist,3**(sum(d*e for d,e in zip(depths,DEG))-3)



def categories(low,high):
    costs={}
    for a in product(range(3),repeat=3):
        w=prod([F(1),F(1,3),F(1,6)][v] for v in a)*F(9,8)**3
        for mask in range(256):
            costs[a,mask]=w/26**mask.bit_count()
    for depths in product(*[range(3//d+1) for d in DEG[:14]]):
        degree=sum(d*k for d,k in zip(DEG,depths))
        if degree<=3:
            a=tuple(min(k,2) for k in depths[:3])
            mask=sum(1<<i for i,k in enumerate(depths[6:]) if k)
            costs[a,mask]-=F(1,3**degree)
    for row in low+high:
        mask=sum(1<<(p-6) for p in row if p>=6)
        w=prod(sum(F(1,3**(DEG[p]*k))for k in range(t.limits(p,v,m.cap)[0],t.limits(p,v,m.cap)[1]+1))
               for p,v in row.items() if p>=3)
        parts=[]
        for p in range(3):
            l,r=t.limits(p,row.get(p,ROOT),m.cap)
            parts.append([(k,F(1,3**k))for k in range(l,r+1)])
        for x,y,z in product(*parts):
            a=tuple(min(t[0],2)for t in (x,y,z))
            costs[a,mask]-=w*x[1]*y[1]*z[1]
    assert min(costs.values())>=0
    return costs


def agree(a,removed):
    weights=[3**sum(min(h,len(f.get(p,ROOT).word))for p,h in enumerate(a)) for f in removed]
    sets=set()
    for x in product(*[list(product(range(3),repeat=h))for h in a]):
        sets.add(frozenset(i for i,f in enumerate(removed)if
            all(x[p][:len(v.word)]==v.word[:a[p]] for p,v in f.items())))
    return weights,[s for s in sets if not any(s<t for t in sets)]

chosen=[[12,17,7,18,13,17,8,22],[17,17,13,12,19,17,19,17],[12,17,17,12,7,19,17,10],
        [17,17,12,19,20,18,16,21],[12,18,12,7,20,17,19,20],[17,19,17,18,11,17,13,17],
        [19,17,18,21,22,16,22,24]]


def caps(removed,costs,choices):
    weights={a:agree(a,removed)for a in product(range(3),repeat=3)}
    ampl={mask:[prod(F(729,28*d)for j,d in enumerate(ds)if (mask>>j)&1)for ds in choices]for mask in range(256)}
    subtotal=[F(0)]*9
    for (a,mask),w in costs.items():
        mult,groups=weights[a]
        subtotal[mask.bit_count()]+=w*max(sum(mult[i]*ampl[mask][i]for i in group)for group in groups)
    return subtotal


def measure(removed,low,groups,reserved):
    mass=[None]*7
    payment=[F(0)]*7
    for z,rows in groups.items():
        h,total=histogram(low,removed,rows,reserved,z)
        for i,table in enumerate(h):
            d=chosen[i][z-6]
            a=F(sum(table.values()),total)
            assert mass[i] is None or mass[i]==a
            mass[i]=a
            payment[i]+=F(sum(max(0,d-k)*v for k,v in table.items()),total*d)
    return mass,payment

def charge(ds,chosen_i,schedule):
    # Upper-rounded positive part, in the same units as verify_f3_low_sieve.
    limit = max(t for e, m, t in schedule)
    hist, mass, mean, third = start(limit, ds)
    for d in chosen_i:
        N=27
        w=F(729,28*d)
        hist,_=histogram_block(hist,limit,1,N,3,w/N,{})
        mean*=1+w/(N-1)
        third*=1+w*F(7*N*N-2*N+1,(N-1)**3)
    charges = {}
    for e, m, t in schedule:
        N = 3**e
        assert 0 < t < N-1 and e >= 6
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
    return [ceil(c*10**8) for c in charges.values()]




def check():
    low,removed,groups,reserved,high=collect()
    mass,loss=measure(removed,low,groups,reserved)
    base=caps(removed,categories(low,high),chosen)
    sched=[(6,5,360),(7,primes(3,7),840),(8,primes(3,8),2150),(9,primes(3,9),5400)]
    new=[]
    for fixed,ds in zip(removed,chosen,strict=True):
        h=[len(fixed.get(p,ROOT).word) for p in range(6)]
        new.append(sum(charge(h,ds,sched)))
    S=10**8
    lower=[int(S*x)for x in mass]
    loss=[ceil(S*x)for x in loss]
    old=[ceil(S*x)for x in base]
    print("conditional masses",lower)
    print("discarded",loss)
    print("old axes",old)
    print("full tail",new)
    delta=sum(lower)-sum(loss)-sum(old)-sum(new)
    print("deficit in units of 1e-8",delta)
    assert delta>400000


if __name__=="__main__":
    check()
