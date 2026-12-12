"""A finite covering of F_3[x] with eight degree-three moduli."""
from itertools import combinations, product


import verify_f3_shared_quartics as m
from verify_f3_shared_quartics import old, Part, ROOT, Q, DEG

# Keep the old six panels as proxies until the quartic construction is verified.
# Within this file the eight cubic labels are numbered 0 through 7.
t = old.t
S = [Part((h,)) for h in t.H]
E = [Part((2,), h) for h in t.H]


def combine(p, digits, pool, word=()):
    return t.arrow(p, word, digits, pool[:len(digits)])


def crossing(pool, columns):
    """Direct groups then use remaining strips and pairwise intersections."""
    n = len(pool)
    result = list(pool)
    rest = []
    for p, ds in columns:
        b = len(ds)
        for start in range(0,n-b+1,b):
            result.append(combine(p, ds, pool[start:]))
        r = n%b
        result0 = combine(p, ds[:r], pool[n-r:])
        rest.append((p, ds[r:], result0))
    family = [r for _, _, group in rest for r in group]
    p, left, _ = rest[0]
    q, right, _ = rest[1]
    pairs = list(product(left, right))
    family += [r | {p:Part((),i), q:Part((),j)}
               for (i,j), f in zip(pairs,pool) for r in f]
    if len(pairs)>n:
        z, last, _ = rest[2]
        extra = list(product(sorted({i for i,_ in pairs[n:]}), last))
        assert len(extra)<=n
        family += [r | {p:Part((),i), z:Part((),j)}
                   for (i,j), f in zip(extra,pool) for r in f]
    result.append(family)
    return result


def shallow():
    pool = t.low_bank(S)
    # Some two of the three binary exits agree.
    pool.append([{i: Part(S[i].word,d), j: Part(S[j].word,d)} |
                 ({k:S[k]} if d else {})
                 for i,j in combinations(range(3),2) for k in [3-i-j]
                 for d in (0,1)])
    assert len(pool)==15
    return crossing(pool, [(5,tuple(range(2,8))), (3,(0,2,3,4,5,6,7)),
                           (4,(0,2,3,4,5,6,7))])


def double():
    pool = [[{}], [{0:S[0]}], [{2:Part((0,))}], [{0:S[0],2:Part((0,))}],
            [{0:Part((1,),0)}, {0:Part((1,),1), 2:Part((0,))}],
            [{2:Part((0,),0)}, {2:Part((0,),1), 0:S[0]}]]
    for p, w in [(1,()),(4,(0,))]:
        pool = old.grow(pool, p, [Part(w[:j]) for j in range(len(w)+1)],
                        [Part(w,d) for d in range(3**DEG[p]-1)])
    assert len(pool)==19
    for p in (3,5):
        pool += [combine(p,tuple(range(8)),pool[i:]) for i in range(0,len(pool)-7,8)]
    return pool


def deep(axes):
    target = [E[p] if p in axes else S[p] for p in range(3)]
    pool = t.low_bank(target)
    if len(axes)==1:
        # Place the two common projections first in each binary group.
        common=[]
        for i in range(3):
            if i in axes:continue
            j = 3-i-axes[0]
            common.extend([[{i:Part(S[i].word,0)}, {i:Part(S[i].word,1), j:S[j]}]])
        pool = pool[:12]+common+[
             t.arrow(i,S[i].word,(0,1),[[{axes[0]:v}], [{axes[0]:v, j:S[j]}]])
             for i in range(3) if i not in axes for j in (3-i-axes[0],)
             for v in (Part((2,)),E[axes[0]])]
    ds = [(q,tuple(range(8)) if v in axes else
           (0,2,3,4,5,6,7) if q!=5 else tuple(range(2,8)))
          for q,(_,_,v,_,_) in zip(Q,t.PAIR)]
    for q,d in sorted(ds,key=lambda x:len(x[1])):
        pool += [combine(q,d,pool[i:]) for i in range(0,len(pool)-len(d)+1,len(d))]
    return pool


def base_banks():
    return [shallow(),double()]+[deep(axes) for d in (1,2) for axes in combinations(range(3),d)]


def cost(f):
    return sum(t.size(r,m.cap) for r in f)


def donors(discounts):
    """Reserve fixed initial digits. Only these can justify a discount."""
    banks = base_banks()
    for i,pool in enumerate(banks):
        assert pool[0]==[{}]
        assert len(pool)==(22,23,27,27,24,31,31,31)[i]
        banks[i] = [pool[0]]+sorted(pool[1:],key=cost)[:26]
    extra = {k:{d for d,f in enumerate(banks[k][1:]) if f in deep((k-2,))[12:14]} for k in (2,3,4)}
    initial = [t.arrow(i,(),range(len(pool)-1),pool[1:]) for i,pool in enumerate(banks,6)]
    used=set()
    for i, target, donors in [
        (0,dict(enumerate(S)),[2,3,4,5,6]),
        (4,dict(enumerate([S[0],S[1],E[2]])),[6,7,5]),
        (1,old.parent(1,0),[(2,5),(0,6),3,4])]:
        pool=banks[i]
        def attach(j,group):
            cols=[]
            for k in group:
                assert k!=j and (k,j) not in used and (j,k) not in used
                used.add((j,k))
                hit=extra[k].copy() if i==0 and k in extra else set()
                hit|={r[6+k].exit for r in initial[k] if
                     all(p==6+k or v==target.get(p) or
                         v.exit is None and target.get(p,ROOT).word[:len(v.word)]==v.word
                         for p,v in r.items())}
                discounts.setdefault(i,{})[k]=hit
                cols.append((6+k,tuple(d for d in range(26) if d not in hit)))

            ordered=sorted(pool,key=cost)
            if len(group)==1:
                q,ds=cols[0]
                pool.append(combine(q,ds,ordered))
            else:
                pool.append(crossing(ordered,cols)[-1])
        for j in donors:
            attach(i,j if isinstance(j,tuple) else (j,))
    assert all(len(pool)==27 for pool in banks)
    return banks,initial,[r for z,pool in enumerate(banks,6) for r in t.arrow(z,(),range(26),pool[1:])]


def skeleton():
    rows = []
    for r in m.core():
        if max(r)>=6 and len(r)>1:continue
        if 4 in r and r[4].exit==0 and set(r)=={0,4}:
            rows.extend(old.trim(r))
        else:
            rows.append(r)
    rows.append({4:Part((0,8,8))})
    return rows


def fill(rows,mods):
    # An added row uses exactly one cubic label. Test the full intervals.
    def moduli(row):
        return old.keys_of(tuple((p,*t.limits(p,row[p],m.cap)) for p in sorted(row)))
    occupied={k for r in rows if sum(p>=6 for p in r)<=1 for k in moduli(r)}
    projections=[]
    for choices in product(*( (t.ROOT,t.Part((2,)),t.Part((2,),h)) for h in t.H)):
        r={p:v for p,v in enumerate(choices) if v!=t.ROOT}
        projections.append([r])
    pending=[]
    for j in range(3,6):
        low=projections+[t.attach(f,3,t.Part((),j)) for f in projections]
        assigned=False
        for z in range(6,14):
            pool=[]
            for aux in (None,4,5):
                if aux is None:
                    digits=[0]
                else:
                    digits=range(3,8)
                marker={z:t.Part((),0)}
                if aux is not None:
                    marker[aux]=t.Part((),0)
                free=[f for f in low if all(occupied.isdisjoint(moduli(r|marker)) for r in f)
                      and (aux is not None or all(f))]
                if aux is None:
                    pool.extend(free)
                else:
                    k=len(digits)
                    pool.extend(t.arrow(aux,(),digits,free[i:i+k]) for i in range(0,len(free)-k+1,k))
            if len(pool)>=26:
                added=t.arrow(z,(),range(26),pool[:26])
                for r in added:
                    occupied.update(moduli(r))
                mods.append(added)
                rows.extend(added)
                assigned=True
                break
        if assigned:
            continue
        pending.append(j)
    assert not pending
    return rows


def complement(target):
    """A disjunction of ordinary cylinders outside a product target."""
    res=[]
    for p,v in target.items():
        N=3**DEG[p]
        for j,d in enumerate(v.word):
            res.extend({p:Part(v.word[:j]+(k,))} for k in range(N) if k!=d)
        if v.exit is not None:
            res.extend({p:Part(v.word,k)} for k in range(N-1) if k!=v.exit)
            res.append({p:Part(v.word+(N-1,)*(m.cap(p,v.word)-len(v.word)))})
    return res


def regions():
    return [dict(enumerate(S)), old.parent(1,0)]+[
        {p:E[p] if p in axes else S[p] for p in range(3)}
        for d in (1,2) for axes in combinations(range(3),d)]


def audit(banks,initial,discounts,base,mods):
    low=[r for r in base if max(r)<6]+list(m.panels())
    def check(rows):
        return t.check_finite_union(rows,DEG[:6],m.cap)
    all_deep=[dict(enumerate(E))|{3:Part((),j)} for j in range(3,6)]
    assert check(low+regions()+all_deep)==41
    assert len(mods)==3
    assert all({p:Part((26,26))} in base for p in range(6,14))
    for i,target in enumerate(regions()):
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
    for k,added in enumerate(mods):
        z=max(added[0])
        assert all(max(r)==z and r[z].word==() and z>=6 for r in added)
        for digit in range(26):
            proj=[{p:v for p,v in r.items() if p!=z} for r in added if r[z].exit==digit]
            if {} not in proj:check(low+complement(all_deep[k])+proj)
    print("all deep ok")

HELP = (
    (), (0,11,9,13,12), (0,1,10,9,14), (8,2,9), (3,9,6,8,0), (4,3,8,6,9),
    (8,14,12,13,3,10,2), (6,12,13,14,4,1,10), (7,12,14,13,11,10,1),
    (), (9,1,15,12,17), (10,9,2,14,12), (), (12,14,10,15,11),
    (12,16,9,10,17), (14,11,12), (17,15,9,12,11), (15,11,12,13,9),
)


def build(check=False):
    discounts = {}
    banks, initial, modules = donors(discounts)
    mods = []
    base = skeleton()
    rows = fill(base+modules, mods)
    if check:
        audit(banks, initial, discounts, base, mods)
    targets = [s for block,p in zip(m.panels(),m.AXES,strict=True)
               for s in m.split(block,p)]
    return rows, targets


def quartics(rows, targets):
    pools = [m.build_bank(rows,s) for s in targets]
    print("lengths", list(map(len,pools)),flush=True)
    edges = set()
    for i,(target,helpers) in enumerate(zip(targets,HELP,strict=True)):
        pool = pools[i][:81]
        digits = {p:m.missing(rows,target,p) if p not in target else range(3**DEG[p]-1)
                  for p in range(14)}
        m.audit_inputs(target,pool,digits)
        stats = m.statistics(pool,target)
        for j in helpers:
            assert i!=j and (j,i) not in edges and (i,j) not in edges
            edges.add((i,j))
            active = sorted(set(range(81))-m.spill(pools[j],target))
            assert 0<len(active)<=len(stats)<81
            chosen = sorted(range(len(stats)),key=stats.__getitem__)[:len(active)]
            assert all(14+j not in r for k in chosen for r in pool[k])
            pool.append([r | {14+j:Part((d,))} for d,k in zip(active,chosen) for r in pool[k]])
            stats.append(m.grouped([stats[k] for k in chosen]))
        assert len(pool)==81
        yield [r | {14+i:Part((d,))} for d,f in enumerate(pool) for r in f], m.grouped(stats)
    assert len(edges)==77


def verify():
    rows,targets=build(True)
    tails=m.guards(targets)
    total,lo,hi=t.inspect(rows+tails,cutoff=m.cap)
    small = [r for r in rows if sum(DEG[p]*t.limits(p,v,m.cap)[0]
                                    for p,v in r.items())==3]
    assert (total,lo,hi)==(538445,3,43)
    assert lo==3 and len(small)==8
    for column,(count,degree) in quartics(rows,targets):
        assert cost(column)==count
        assert max(sum(DEG[p]*t.limits(p,v,m.cap)[1] for p,v in r.items())
                   for r in column)==degree
        hi=max(hi,degree)
        total+=count
    assert (total,lo,hi)==(53283845,3,67)
    print("classes",total,"degree range",lo,hi,"cubic moduli",len(small))


def iter_classes():
    """Stream concrete congruences as dictionaries of local prefix words."""
    rows,targets=build()

    def expand(row):
        choices=[]
        for p,v in row.items():
            if v.exit is None:
                choices.append((v.word,))
            else:
                choices.append(tuple(v.word+(3**DEG[p]-1,)*k+(v.exit,)
                                     for k in range(m.cap(p,v.word)-len(v.word))))
        for words in product(*choices):
            yield dict(zip(row,words))

    for row in rows+m.guards(targets):
        yield from expand(row)
    for column,_ in quartics(rows,targets):
        for row in column:
            yield from expand(row)


if __name__=="__main__":
    verify()
