"""Finite projection tests using the certified tail in reciprocal_min18_price85."""
from itertools import product
from collections import Counter
from math import prod
from functools import lru_cache
import sys
from reciprocal_min18_overlap import (profile, price, A, T, caps, core, canonical,
                                      beta, F, boxes, primes)
from reciprocal_min18_packing import residues

# Atoms: two binary digits; on 3,5 first digit and colour of the
# next nonzero digit; on 7 colour of the first nonzero digit.
def projected():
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
    plane=hits.copy()
    for i in range(0,len(hits),6):
        plane[i:i+6]=[min(hits[i:i+6])]*6
    out={}
    for v in product(range(2),range(3),range(3),range(2)):
        count=Counter(tuple(w[:i] for w,i in zip(cell,v)) for cell,h in zip(cells,plane if v[-1] else hits) if h)
        den=len(cells)//prod(6 if p==7 and i else p if i==1 else p*(p-1) if i==2 else 1 for p,i in zip(primes,v))
        assert len(cells)%den==0
        out[v]=F(min(count.values()),den) if len(count)*den==len(cells) else F(0)
    return out


tests = [
    (F(4,5), 5201, [3,5,15,5145,6125,7203,9261,9375,10240,10752,10935,11907,
                     12005,12288,12544,13824,15360,15552,15625,15680,16384,16464,
                     17496,19208,19683]),
    (F(9,10), 5203, [729,735,875,1024,1029,1176,1215,1280,1323,1344,1536,1568,
                      1715,1728,1792,1875,1920,1944,1960]),
    (F(1), 5188, [105,175,375,384,392,405,432,441,448,480,486,490,512,560,567,
                   576,588,625,640,648,672,686,729])]

def kind(n):
    v=[]
    for p,t in zip(primes,T):
        k=0
        while n%p==0:
            n//=p
            k+=1
        v.append(min(k,t))
    assert n==1
    return tuple(v)

def main():
    phi=lru_cache(None)(price())
    need=F('.15')*(1-F(472,625))-F('.00522')-beta*F('.030933078776')
    assert need==F('.0052068830404') and A==F(35,8)
    ref=profile()
    assert ref[kind(3)]==F(151,240)
    for scale,bound,mods in tests:
        low={}
        for b in mods:
            q=scale*ref[kind(b)]
            assert q>0
            for d in range(1,b+1):
                if b%d==0:
                    low[d]=max(low.get(d,0),q)
        fee=A*phi(0)-sum((phi(0)-phi(q))/d for d,q in low.items())
        print(scale,len(mods),len(low),float(fee))
        assert fee<F(bound,10**6)<need

    r=projected()
    assert all(r[v]<=ref[v] for v in r)
    assert min(q for v,q in r.items() if not canonical(v))>=F(1,4)
    fee=sum(caps(v)*phi(q) for v,q in r.items())
    total,pool=core(r)
    K=pool[:470]
    assert K[-1][0]>F(1,100000) and max(m for w,m in K)==56000
    rest=total-sum(w for w,m in K)
    print(float(fee),float(rest),float((F('.04')-fee-F('.00522')-rest)/beta))
    assert fee<F('.004822121') and rest<F('.003515847')
    assert F('.04')-F('.004822121')-F('.00522')-F('.003515847')>beta*F('.031108')
    if '--list' in sys.argv:
        wanted={m for w,m in K}
        rows={m:a for a,m in residues(15) if m in wanted}
        assert set(rows)==wanted
        for w,m in K:
            n=m
            while n%7==0:n//=7
            print(m,n,rows[m]%n)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    main()
