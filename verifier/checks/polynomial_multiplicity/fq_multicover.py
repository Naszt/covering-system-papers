"""Finite distinct-modulus multicovers. Each tuple specifies one exit on its support."""
import json
from pathlib import Path
from collections import Counter
from itertools import product, combinations
from math import prod

def binary():
    # a,b are unary exit coordinates. Up to four copies per residual support.
    rows=[dict(a=0),dict(b=0),dict(a=0,b=0)]
    def add(**r):
        j=sum(s.keys()-{'a','b'}==r.keys() for s in rows)
        assert j<4
        rows.append(r|{p:0 for i,p in enumerate('ab') if j>>i&1})
    for i in (0,0,1,2):add(z=i)
    for p in 'tu':
        for i in range(4):add(**{p:i})
    for z,t in [(0,4),(1,4),(1,5),(2,4)]:add(z=z,t=t)
    for z,u in product((1,2),(4,5)):add(z=z,u=u)
    for t,u in product((5,6),(5,6)):add(t=t,u=u)
    for t in (5,6):add(z=0,t=t,u=4)
    for r,s,p,v in [('i','j','t','u'),('j','k','u','t')]:
        # Twelve direct positions, two from seven-way partitions, one borrowed.
        bank=[[{}]]*4+[[{p:6}]]*4+[[{'z':1},{'z':2,p:6}]]*4
        for i,f in enumerate(bank):
            for w in f:add(**{r:i,**w})
        # For the auxiliary partition both z values must have the same v.
        # Each of 12 inputs is valid; a second partition needs two more.
        for i in range(12):
            for w in bank[i]:add(**{r:12+i//7,v:i%7,**w})
        for i in range(11):
            for w in bank[i]:add(**{r:14,s:4+i,**w})
    for i,w in enumerate(([{}]*4+[{'z':2}]*4+[{'t':5}]*4+[{'z':2,'t':5}]*4)[:15]):
        add(k=i,**w)
    for h,w in enumerate(([{}]*4+[{'t':6}]*4+[{'u':6}]*4+[{'t':6,'u':6}]*4)[:15]):
        add(i=13,j=13,k=h,**w)
    return rows

def linear3():
    return [{p:0}for p in 'abc']+[dict(a=1,b=1),dict(b=1,c=1),dict(a=0,c=1),dict(a=1,b=0,c=1)]

def pool3():
    low=linear3()
    cells=[dict(zip('abc',x))for x in product(range(2),repeat=3)]
    want=[x for x in cells if sum(r.items()<=x.items()for r in low)==2]
    assert len(want)==5 and all(sum(r.items()<=x.items() for r in low)>=2 for x in cells)
    groups=[[{}],[dict(a=1),dict(a=0,b=1,c=0)],[dict(b=1),dict(a=1,b=0)],
            [dict(c=0),dict(a=1,c=1)],[dict(b=1,c=0)]]
    def fill(axes,positions):
        for f,w in zip(groups,positions):
            low.extend(r|dict(zip(axes,w))for r in f)
    L,H=(4,5),(6,7)
    for p in 'xyz':fill(p,[(i,)for i in range(5)])
    for pq,u,v in [('xy',L,L),('xz',H,L),('yz',H,H)]:
        fill(pq,product(u,v))
    fill('xyz',product([5],H,L))
    cubes=[(x,dims)for x in want for dims in ((L,H,L),(H,L,H))
           if x['b']!=1 or x['c']!=0 or dims==(H,L,H)]
    return low,cubes

def ternary():
    rows,cubes=pool3()
    assert len(cubes)==8
    for t,(x,dims) in zip('ijklmnop',cubes):
        pool=[[{p:x[p]for i,p in enumerate('abc')if j>>i&1}]for j in range(8)]
        for p,vs in zip('xyz',dims):
            pool+=[[r|{p:d}for f,d in zip(pool[j:j+2],vs)for r in f]for j in range(0,len(pool),2)]
        assert len(pool)==27
        rows.extend(r|{t:k}for k,f in enumerate(pool[:26])for r in f)
    return rows

def quaternary():
    def at(w):return {p:int(d)for p,d in zip("abcd",w)if d!='-'}
    rows=list(map(at,("0---","-0--","--0-","---0","11--","1-1-","2--1","-11-","-2-1","--22",
                     "-121","2-12","22-2","122-","2102")))
    singles=dict(zip("efgh",map(at,("1021","1202","2122","2210"))))
    def ancestors(x):
        return [{p:x[p]for p in keys}for i in range(len(x)+1)for keys in combinations(x,i)]
    for p,x in singles.items():
        rows.extend(r|{p:d}for d,r in enumerate(ancestors(x)[:15]))
    for p,x,u,ds in [('i',at('-212'),'a',(0,1)),('j',at('2-20'),'b',(1,2))]:
        a=ancestors(x)
        bank=[[r]for r in a]+[[a[k]|{u:ds[0]},a[k+1]|{u:ds[1]}] for k in range(0,8,2)]
        def miss(h):return [i for i,r in enumerate(ancestors(singles[h])[:15])if not r.items()<=x.items()]
        for h in sorted(singles,key=lambda h:len(miss(h)))[:3]:
            assert len(miss(h))<=len(bank)
            bank.append([r|{h:d}for d,f in zip(miss(h),bank)for r in f])
        rows.extend(r|{p:d}for d,f in enumerate(bank)for r in f)
    return rows

def finish(deg,rows,L,d,base):
    # After h consecutive last digits, rank j is available if h >= sum(base**i,i=1..j).
    # A rank-j coordinate reserves exactly base**j distinct positive exponents.
    J=1
    while base**J<L:J+=1
    edges=[sum(base**i for i in range(1,j+1))for j in range(J+1)]
    def ways(n,k):
        if not n:
            if not k:yield ()
            return
        for j in range(k+1):
            for v in ways(n-1,k-j):yield (j,)+v
    total=0
    hi=0
    guards=set()
    for r in rows:
        axes=sorted(r)
        for k in range(J):
            for js in ways(len(r),k):
                total+=base**(k+len(r))
                hi=max(hi,sum(deg[p]*edges[j+1]for p,j in zip(axes,js)))
        for js in ways(len(r),J):
            guards.add(tuple((p,j)for p,j in zip(axes,js)if j))
    for g in guards:
        assert prod(edges[j]-edges[j-1]for p,j in g)>=L
        hi=max(hi,d+sum(deg[p]*edges[j]for p,j in g))
    return total+L*len(guards),hi,base,J,total,len(guards)

def audit(q,deg,rows,m):
    axes=list(deg)
    assert all(set(r)<=set(axes)for r in rows)
    assert len({frozenset(r)for r in rows})==len(rows) and all(rows)
    for r in rows:
        assert all(0<=d<q**deg[p]-1 for p,d in r.items())
    mask=[]
    for p,e in deg.items():
        mask.append([sum(1<<i for i,r in enumerate(rows)if r.get(p,d)==d) for d in range(q**e-1)])
    counts=Counter()
    if q==3:
        # On each low fibre the eight high coordinates minimize independently.
        assert all(len(set(r)-set('abcxyz'))<=1 for r in rows)
        mask=mask[:6]
    def scan(k,alive):
        if k==len(mask):
            if q==3:
                freq={p:[0]*26 for p in axes[6:]}
                low=0
                while alive:
                    r=rows[(alive&-alive).bit_length()-1]
                    alive&=alive-1
                    for p in set(r)&freq.keys():freq[p][r[p]]+=1
                    if not (set(r)&freq.keys()):low+=1
                counts[low+sum(min(v)for v in freq.values())]+=1
            else:counts[alive.bit_count()]+=1
        else:
            for b in mask[k]:scan(k+1,alive&b)
    if q==4:
        # On each linear fibre minimize over all four single helpers and
        # both pair columns. Only one additional hit can be required.
        for x in product(range(3),repeat=4):
            low=dict(zip("abcd",x))
            active=[{p:d for p,d in r.items()if p not in low}for r in rows
                    if all(low.get(p,d)==d for p,d in r.items())]
            n=active.count({})
            assert n>=1
            if n>=2:counts['already']+=1;continue
            def escapes(f,axes):
                if {} in f:return False
                if not f:return True
                if any(all({p:i}in f for i in range(15))for p in axes):return False
                p=axes[0]
                for d in range(15):
                    tail=[{k:v for k,v in r.items()if k!=p}for r in f if r.get(p,d)==d]
                    if escapes(tail,axes[1:]):return True
                return False
            assert not escapes([r for r in active if r],"ijefgh")
            counts['completed']+=1
    else:scan(0,(1<<len(rows))-1)
    print(q,len(rows),sorted(counts.items()))
    if q!=4:assert min(counts)>=m
    else:assert m==2
    d=max(deg.values())+1
    L=m*q**d
    stats=min(finish(deg,rows,L,d,b)for b in range(2,6))
    assert stats[:2]=={2:(102884241,1497),3:(436237359,1110),4:(52017532,522),5:(96362,51)}[q]
    print('joint cutoff',stats)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

if __name__=='__main__':
    audit(2,dict(a=1,b=1,z=2,t=3,u=3,i=4,j=4,k=4),binary(),6)
    audit(3,dict(a=1,b=1,c=1,x=2,y=2,z=2,**dict.fromkeys("ijklmnop",3)),ternary(),3)
    audit(4,dict.fromkeys("abcd",1)|dict.fromkeys("efghij",2),quaternary(),2)

    tables=Path(__file__).resolve().parents[2]/"examples"/"exit-tables.json"
    t=json.loads(tables.read_text(encoding="utf8"))["small_fields"]
    words=t["q=5"][:15]+t["finite-q5-last"]
    assert all(len(w)==5 for w in words)
    rows=[{p:int(x) for p,x in zip("abcde",w) if x!="."} for w in words]
    audit(5,dict.fromkeys("abcde",1),rows,1)
