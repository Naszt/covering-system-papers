"""Finite distinct cover over F_3[x] with six cubic moduli."""
from collections import Counter
from functools import cache
from verify_f3_seven_cubics import (Part,ROOT,Q,DEG,t,S,E,L,ALL,m,e,old,
    combine,complement,skeleton,shallow)
import f3_mixed_inputs as mi
from itertools import combinations,product
H=t.H
B=[Part((1-h,)) for h in H]


def cap(p,w):
    if p<3 and w in mi.depth_overrides(p):return mi.depth_overrides(p)[w]
    return m.cap(p,w)


def cost(f):
    return sum(t.size(r,cap) for r in f)


def setup():
    # Strip only the shallow ABC term in the old triple. The paired Q
    # permutations preserve all terms used to settle EEE before Q1=3.
    base=[]
    for i,r in enumerate(skeleton()):
        if i==6:
            assert r=={p:Part((),1-h)for p,h in enumerate(H)}
            base+=old.trim(r)
            continue
        r=mi.flip_opposite(r)
        if i in (132,133,138,139):
            q=max(r)
            assert r[q].exit in (0,1)
            r=r|{q:Part((),1-r[q].exit)}
        base.append(r)
    base+=[{4:Part((),0),5:Part((),0)}]
    for p in range(3):base+=mi.extra_guards(p)
    return base


def targets():
    return [dict(enumerate(parts)) if isinstance(parts,list) else parts for parts in (
        S, old.parent(1,0), [E[0],L[1],S[2]], [S[0],E[1],L[2]],
        [S[0],S[1],E[2]], old.parent(2,0), [E[0],S[1],E[2]], B)]

def double(q,reverse=False):
    # This nine-input arrangement shares four projections with H and
    # three with its opposite 010 when reverse=True.
    u,a,v,b,w=t.PAIR[q-3]
    x={u:B[u]};y={v:S[v]}; z={w:Part((),1-H[w])}; h={w:L[w]}
    if reverse:x,y,z,h,u,v=y,x,h,z,v,u
    def X(k):return {u:Part(x[u].word,k)}
    def Y(k):return {v:Part(y[v].word,k)}
    pool=[[{}],[x],[y],[x|y],[z,y|h],[x|z,x|y|h],
           [X(0)|y,X(1),X(0)|z],[x|Y(0)|z,Y(0)|h,Y(1)],
           [X(0)|Y(0)|z,X(0)|y|h,x|Y(1),X(1)|Y(0)]]
    pool=old.grow(pool,q,[ROOT,Part((0,))],[Part((0,),j) for j in ALL])
    assert len(pool)==19
    return e.crossing(pool,[(9-q,tuple(range(1,8))),(3,ALL)])


def doubledeep():
    bank=e.deep((0,2))
    for i,j in ((2,2),(3,1),(12,0)):
        bank[i]=[{j:L[j]}]
    bank[14]=bank[14]+[{0:B[0],2:B[2]}]
    # Use original ancestors under B rather than the coarsened versions above.
    lower=[f for f in e.deep((0,2))[:18] if 1 not in f[0]][1:]
    bank[18:22]=[combine(1,(0,1),lower[j:],S[1].word) for j in (0,2,4,6)]
    return [f for i,f in enumerate(bank) if i not in (1,6,7,30)]

def banks0():
    return [shallow(),double(4,True),mi.mixed(0),mi.mixed(1),mi.single(2),double(5,True),doubledeep(),mi.opposite()]

PLAN=[[4,1,5,6,7],[4,6,5],[5,6,(0,7),1,4],[1,6,(0,7),2,4],[6],[3,6,4],[],[1,5,6,4]]


def donors6(b,low,plan=PLAN):
    # Digit exclusions are certified solely against the frozen initial
    # assignments. A failed exclusion never authorizes a skipped digit.
    discounts={}
    initial=[t.arrow(i,(),range(len(pool)-1),pool[1:]) for i,pool in enumerate(b,6)]
    for i,tgt in enumerate(targets()):
        pool=b[i]
        off=low+complement(tgt)
        def hits(j):
            res=set()
            for d in range(26):
                f=[{p:v for p,v in r.items() if p!=6+j} for r in initial[j] if r[6+j].exit==d]
                if not f:continue
                try:t.check_finite_union(off+f,DEG[:6],cap)
                except AssertionError:continue
                res.add(d)
            discounts.setdefault(i,{})[j]=res
            return tuple(k for k in range(26)if k not in res)
        for step in plan[i]:
            ordered=sorted(pool,key=cost)
            if type(step)==int:
                ds=hits(step)
                assert 0<len(ds)<=len(pool)
                pool.append(combine(6+step,ds,ordered))
            else:
                cols=[(j+6,hits(j))for j in step]
                assert all(len(ds)>len(pool) for _,ds in cols)
                pool.append(e.crossing(ordered,cols)[-1])
    assert all(len(pool)==27 for pool in b)
    return discounts,initial,[r for z,pool in enumerate(b,6) for r in t.arrow(z,(),range(26),pool[1:])]



def audit(banks,initial,discounts,base):
    low=[r for r in base if max(r)<6]+list(m.panels())
    def check(rows):
        return t.check_finite_union(rows,DEG[:6],cap)
    all_deep=[dict(enumerate(E))|{3:Part((),j)} for j in range(3,6)]
    assert check(low+targets()+all_deep)==79
    assert all({p:Part((26,26))} in base for p in range(6,14))
    for i,target in enumerate(targets()):
        off=low+complement(target)
        for z,ds in discounts.get(i,{}).items():
            for d in ds:
                projected=[{p:v for p,v in r.items() if p!=6+z}
                           for r in initial[z] if r[6+z].exit==d]
                check(off+projected)
        order=list(reversed(discounts.get(i,{})))
        tested=set()
        for f in banks[i][1:]:
            # Eliminate the auxiliary axes, newest first.
            assert all(p<6 or p-6 in order for r in f for p in r)
            live={frozenset(range(len(f)))}
            for z in order:
                if not any(6+z in r for r in f):continue
                hits = discounts[i][z]
                cols={frozenset(j for j,r in enumerate(f) if 6+z not in r or
                                 r[6+z]==Part((),digit)) for digit in range(26) if digit not in hits}
                live={x & y for x in live for y in cols}
            for cell in live:
                proj=[{p:v for p,v in f[j].items() if p<6} for j in cell]
                key=frozenset(frozenset(r.items()) for r in proj)
                if {} not in proj and key not in tested:
                    check(off+proj)
                    tested.add(key)
        print("module",i,len(tested),flush=True)

def raw(check=False):
    base=setup()
    low=[r for r in base if max(r)<6]+list(m.panels())
    b=banks0()
    discounts,initial,rows=donors6(b,low)
    if check:audit(b,initial,discounts,base)
    return base+rows



def projection_index(rows):
    taken={}
    for r in rows:
        key=frozenset(p for p in r if p>=3)
        depths=[]
        for p,v in r.items():
            if p>=3:
                a,b=t.limits(p,v,cap)
                if a>2:break
        else:
            for p in range(3):
                a,b=t.limits(p,r.get(p,ROOT),cap)
                depths.append(set(min(2,d)for d in range(a,min(b,3)+1)))
            taken.setdefault(key,set()).update(product(*depths))
    return taken

def active(rows):
    ds={}
    for z in range(6,14):
        hit={r[z].exit for r in rows if z in r and r[z].exit!=None and
            all(p==z or p<3 and (v==E[p] or v==L[p] or v==Part((2,))) for p,v in r.items())}
        ds[z]=tuple(d for d in range(26) if d not in hit)
    return ds

def deep_blocks(rows):
    # On EEE the low rows already leave only three by five by five cells.
    low=[r for r in rows if max(r)<6]+list(m.panels())
    def verify(rows):
        return t.check_finite_union(rows,DEG[:6],cap)
    off=low+complement(dict(enumerate(E)))
    for p in Q:
        for k in range(3):
            verify(off+complement({p:Part((),k)}))
    # Q1 exits 6 and 7 were settled by the first six-axis partition.
    # Take one plane using T_6 and its unused projections with labels Q1,Q2.
    counts=projection_index(rows)
    z=12
    digits=active(rows)[z]
    for d in set(range(26))-set(digits):
        verify(off+[{p:v for p,v in r.items() if p!=z} for r in rows
                    if r.get(z)==Part((),d) and all(p==z or p<6 for p in r)])
    def ancestor(a):
        return {p:(Part((2,)) if h==1 else E[p]) for p,h in enumerate(a) if h}
    def expand(r):
        # The guard L_p(222;H_p) closes the omitted long branch.
        for p in range(3):
            if r.get(p)==E[p]:
                base=r.copy()
                del base[p]
                for b in expand(base):
                    for w in ((2,H[p]),(2,2,H[p])):
                        yield b|{p:Part(w)}
                return
        yield r
    def projections(tags):
        used=counts.get(frozenset(tags),set())
        return (a for a in product(range(3),repeat=3) if a not in used)

    pool=[]
    for aux in (None,3,4):
        chosen=[]
        for extra in ((),(5,)):
            tags=(z,)+extra+(() if aux is None else (aux,))
            for a in projections(tags):
                row=ancestor(a)|{p:Part((),3) for p in extra}
                if row or aux is not None:
                    chosen.append(list(expand(row)))
        if aux is None:
            pool+=chosen
        else:
            allowed=range(3,6) if aux==3 else range(3,8)
            n=len(allowed)
            pool+=[combine(aux,allowed,chosen[k:])for k in range(0,len(chosen)-n+1,n)]
    assert len(pool)>=len(digits)
    for group in pool[:len(digits)]:
        verify(off+complement({5:Part((),3)})+group)
    added=t.arrow(z,(),digits,pool[:len(digits)])
    # The three free projections on Q2 Q3 give three lines of length three.
    labels=list(product(range(3,8),range(4,8)))
    lines=list(projections((4,5)))
    assert len(lines)==3
    for a,(b,c) in zip(lines,labels):
        added.append(ancestor(a)|{4:Part((),b),5:Part((),c)})
    cells=[(a,b,c) for a in range(3,6) for b,c in labels[len(lines):]]
    triples=list(projections(Q))
    assert len(triples)==17
    def cell(ds):
        return {p:Part((),d)for p,d in zip(Q,ds)}
    for a,ds in zip(triples,cells):
        added.append(ancestor(a)|cell(ds))
    # One fresh quintic with all 243 actual digits on each remaining cell.
    remaining=cells[len(triples):]
    assert len(remaining)==34
    for j,ds in enumerate(remaining,32):
        basic=[]
        for a in product(range(3),repeat=3):
            for pick in product(range(2),repeat=3):
                row=ancestor(a)|{p:v for (p,v),flag in zip(cell(ds).items(),pick) if flag}
                basic.append(list(expand(row)))
        assert len(basic)==216
        basic.sort(key=cost)
        col=basic+[combine(p,range(26),basic[k:k+26])
                   for p in range(6,10) for k in range(0,8*26,26)]
        added.extend(r|{j:Part((d,))}for d,f in enumerate(col[:243])for r in f)
    return added


def matches(target,v,p):
    return target == v or m.matches(target,v,p)


def covers(family,target,digits=None):
    """Sufficient certificate on the product of allowed exits of target."""
    tests=set()
    for r in family:
        test=[]
        for p,v in r.items():
            node=target.get(p,ROOT)
            if matches(node,v,p):
                continue
            if v.exit is not None and node.exit is None and node.word == v.word:
                test.append((p,v.exit))
            else:
                break
        else:
            if not test:
                return True
            tests.add(tuple(sorted(test)))

    @cache
    def check(cells):
        if () in cells:
            return True
        if not cells:
            return False
        p=Counter(k for c in cells for k,_ in c).most_common(1)[0][0]
        keys=digits[p] if digits is not None else range(3**DEG[p]-1)
        base=set()
        parts={d:set() for d in keys}
        for cell in cells:
            d=next((v for k,v in cell if k==p),None)
            if d is None:
                base.add(cell)
            elif d in parts:
                parts[d].add(tuple(item for item in cell if item[0]!=p))
        return all(check(frozenset(base | block)) for block in parts.values())

    return check(frozenset(tests))



SPLIT=(2,1,0,2,2,1)
HELP=(
    (12,10,11), (11,13,12,9,0), (9,10,13,12,1,0),
    (7,6), (3,0,9), (4,9,3),
    (9,14,13,12), (8,6,(1,0),(4,2),(10,5),14,9,13,12),
    (6,(1,0),(3,2),(5,4),(11,10),14,9,13,12),
    (0,12), (9,1,11), (13,2,15,14,9),
    (10,11,13), (9,10,14), (10,9,12),
    (10,9,16), (12,13,10,9,17), (12,13,10,9,15),
)


def quartic_inputs(rows,targets):
    # A digit may be skipped only by a proof using lower rows alone.
    buckets={p:[[] for _ in range(3**DEG[p]-1)] for p in range(3,14)}
    for r in rows:
        for p,v in r.items():
            if 3<=p<14 and not v.word and v.exit is not None and all(k==p or k<6 for k in r):
                buckets[p][v.exit].append({k:w for k,w in r.items() if k!=p})
    assert all({p:Part((3**DEG[p]-1,)*2)} in rows for p in range(3,14))
    pools=[]
    digits=[]
    for x in targets:
        g={p:tuple(range(3**DEG[p]-1)) if p in x else
           tuple(j for j,f in enumerate(buckets[p]) if not covers(f,x)) for p in range(14)}
        params={p:(1+len(x.get(p,ROOT).word),len(g[p])) for p in range(14)}
        n,seq=m.order(tuple(sorted(params.values())))
        pool=[[{}]]
        for step in seq:
            p=next(p for p in params if params[p]==step)
            del params[p]
            w=x.get(p,ROOT).word
            pool=old.grow(pool,p,[Part(w[:j]) for j in range(len(w)+1)],
                          [Part(w,j) for j in g[p]])
        assert len(pool)==n
        assert all(covers(f,x,g) for f in pool[:81])
        # All ray endpoints in this column equal the legacy endpoints.
        assert all(cap(p,v.word)==m.cap(p,v.word) for f in pool[:81]for r in f
                   for p,v in r.items() if v.exit is not None)
        pools.append(pool[:81])
        digits.append(g)
    return pools,digits


def quartics(rows,targets,help_table=HELP):
    pools,digits=quartic_inputs(rows,targets)
    print("quartic lengths",list(map(len,pools)),flush=True)
    edges=set()
    for i,(x,g,helpers) in enumerate(zip(targets,digits,help_table,strict=True)):
        pool=pools[i]
        stats=m.statistics(pool,x)
        links=[]
        for step in helpers:
            group=step if type(step)==tuple else (step,)
            chosen=sorted(range(len(stats)),key=stats.__getitem__)
            last=[]
            more=[]
            for j in group:
                assert i!=j and (j,i) not in edges and (i,j) not in edges
                edges.add((i,j))
                active=[d for d,f in enumerate(pools[j]) if not covers(f,x,g)]
                # Also use all digits not yet assigned to the donor column.
                active.extend(range(len(pools[j]),81))
                assert len(stats)<81
                if len(group)==1:
                    assert 0<len(active)<=len(stats)
                else:
                    assert len(active)>len(stats)
                    last.append(active[len(stats):])
                more.extend((k,{14+j:Part((d,))}) for d,k in zip(active,chosen))
            if len(group)==2:
                a,b=group
                pairs=list(product(*last))
                assert len(pairs)<=len(chosen)
                more.extend((k,{14+a:Part((d,)),14+b:Part((e,))})
                            for (d,e),k in zip(pairs,chosen))
            links.append(more)
            stats.append((sum(stats[k][0] for k,_ in more),
                          max(stats[k][1]+4*len(tag) for k,tag in more)))
        assert len(stats)==81
        yield i,pool,links,m.grouped(stats)


def column_rows(i,pool,links):
    def inputs(d):
        if d<len(pool):
            yield from pool[d]
        else:
            for k,labels in links[d-len(pool)]:
                assert k<d
                for r in inputs(k):
                    assert not labels.keys()&r.keys()
                    yield r|labels
    for d in range(81):
        for r in inputs(d):
            assert 14+i not in r
            yield r|{14+i:Part((d,))}


def assemble(check=False):
    rows=raw(check)
    panels=[s for x,p in zip(m.panels(),SPLIT,strict=True)for s in m.split(x,p)]
    other=deep_blocks(rows)+m.guards(panels)
    return rows,panels,other


DEGREES=DEG+(5,)*34


def verify():
    rows,panels,other=assemble(True)
    total,lo,hi=t.inspect(rows+other,DEGREES,cap)
    small=[]
    for r in rows+other:
        if sum(DEGREES[p]*t.limits(p,v,cap)[0] for p,v in r.items())==3:
            small.append(tuple(t.limits(p,r.get(p,ROOT),cap)[0]for p in range(3)))
    assert sorted(small)==sorted((i,j,3-i-j)for i in range(3)for j in range(3)
                                 if {i,j,3-i-j}=={0,1,2})
    print("without quartic columns",total,lo,hi,flush=True)
    for i,pool,links,(n,degree) in quartics(rows,panels):
        # Check actual symbolic rows independently of the recursive counts.
        actual=top=0
        for r in column_rows(i,pool,links):
            actual+=t.size(r,cap)
            top=max(top,sum(DEGREES[p]*t.limits(p,v,cap)[1]for p,v in r.items()))
        assert (actual,top)==(n,degree)
        total+=n
        hi=max(hi,degree)
        print("quartic",i,n,degree,flush=True)
    assert (total,lo,hi)==(189223525,3,73)
    print("classes",total,"degree range",lo,hi,"cubics",len(small))


def iter_classes():
    """Yield local residue words for the actual distinct finite cover."""
    rows,panels,other=assemble()
    def expand(row):
        choices=[]
        for p,v in row.items():
            if v.exit is None:
                choices.append((v.word,))
            else:
                choices.append(tuple(v.word+(3**DEGREES[p]-1,)*k+(v.exit,)
                                     for k in range(cap(p,v.word)-len(v.word))))
        for words in product(*choices):
            yield dict(zip(row,words))
    for r in rows+other:
        yield from expand(r)
    for i,pool,links,_ in quartics(rows,panels):
        for r in column_rows(i,pool,links):
            yield from expand(r)


if __name__=="__main__":
    verify()

