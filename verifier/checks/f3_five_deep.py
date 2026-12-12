"""Adapted from f3_freeaxes_five. Three singletons leave 26 deep columns."""
from itertools import product

import f3_freeaxes_quintics as u
from f3_freeaxes import Part, m, t, Q, DEG, slots


def deep_lines(rows,cutoff):
    counts = u.projection_index(rows,cutoff)
    low = [r for r in rows if max(r)<6]
    off = low+u.v.complement(dict(enumerate(u.v.E)))

    def check(others):
        return t.check_finite_union(off+others,DEG[:6],cutoff)

    # Remove only digits certified on the six lower axes.
    active = {}
    for p in range(6,14):
        assert {p:Part((26,26))} in rows
        ds = []
        for d in range(26):
            projection = [{k:v for k,v in r.items() if k!=p} for r in rows
                          if r.get(p)==Part((),d) and all(k==p or k<6 for k in r)]
            try:
                check(projection)
            except AssertionError:
                ds.append(d)
        active[p] = tuple(ds)
    assert tuple(map(len,active.values()))==(26,25,21,21,25,25,21,26)

    def cell(ds):
        return {p:Part((),d) for p,d in zip(Q,ds) if d is not None}

    def fresh(tags):
        taken = counts.setdefault(frozenset(tags),set())
        a = next((a for a in product(range(3),repeat=3) if a not in taken),None)
        assert a is not None, tags
        taken.add(a)
        return [r|tags for r in u.deep_ancestors(a)]

    def cubic(p,ds):
        return [r for d in active[p] for r in fresh(cell(ds)|{p:Part((),d)})]

    deleted = [(7,7),(7,6),(6,7)]
    direct = [r for y,z in deleted for r in fresh(cell((None,y,z)))]
    direct += fresh(cell((2,4,None)))
    proxy = [(0,3,None),(1,None,3)]
    extra = cubic(8,proxy[0])+cubic(9,proxy[1])
    assigned = {(y,z):[x for x in range(6) if not
                (x==0 and y==3 or x==1 and z==3 or x==2 and y==4)]
                for y,z in product(range(3,8),repeat=2) if (y,z) not in deleted}
    # Pay four singletons directly through T6,T8,T9,T13.
    for yz,p in [((3,4),6),((3,5),9),((3,6),13)]:
        ds = (assigned[yz].pop(),*yz)
        extra += cubic(p,ds)
        proxy.append(ds)
    groups = []
    for yz,xs in assigned.items():
        if len(xs)==6:
            groups.extend([(tuple(xs[:3]),*yz),(tuple(xs[3:]),*yz)])
        else:
            groups.append((tuple(xs),*yz))
    assert len(groups)==31
    cells = [cell((x,y,z)) for xs,y,z in groups for x in xs]
    check(direct+[cell(ds) for ds in proxy]+cells)
    return direct+extra,groups,active


def compress(groups):
    # Join adjacent triples with the same Y,Z, avoiding the last Z slice.
    done = 0
    out = []
    for xs,y,z in groups:
        if len(xs)==3 and done<5 and z!=7 and out and out[-1][1:]==(y,z):
            prev,_,_ = out.pop()
            assert prev+xs==tuple(range(6))
            out.append((prev+xs,y,z))
            done+=1
        else:
            out.append((xs,y,z))
    assert len(out)==26
    return out


def circle(bucket,i):
    return [bucket[(bucket.index(i)+j)%len(bucket)] for j in range(1,(len(bucket)+1)//2)]


def deep(groups,active):
    classes = {k:[i for i,(xs,y,z) in enumerate(groups) if len(xs)==k]
               for k in range(3,7)}
    assert list(map(len,classes.values())) ==[8,5,8,5]
    common = {p:tuple(Part((),d) for d in ds) for p,ds in active.items()}
    common.update({p:tuple(Part((d,)) for d in range(1,81)) for p in range(14,32)})
    for i,(xs,y,z) in enumerate(groups):
        basic = [[r|tag for r in u.deep_ancestors(a)]
                 for tag in ({},{4:Part((),y)},{5:Part((),z)},
                             {4:Part((),y),5:Part((),z)})
                 for a in product(range(3),repeat=3)]
        assert len(basic)==108 and basic[0]==[{}]
        # Put X into the same optimization as the eight T and 18 R.
        todo = common|{3:tuple(Part((),d) for d in xs)}
        col = u.Column(basic)
        n,seq = m.order(tuple(sorted([(108,500)]+[(1,len(ds)) for ds in todo.values()])))
        assert seq[0]==(108,500)
        for _,w in seq[1:]:
            p = next(k for k in todo if len(todo[k])==w)
            col.grow(p,todo.pop(p))
        assert len(col.stats)==min(n,243)
        k = len(xs)
        assert n=={3:244,4:227,5:218,6:213}[k]
        donors = [j for j,(ds,_,_) in enumerate(groups) if len(ds)<k]+circle(classes[k],i)
        bucket = classes[k]
        if len(bucket)%2==0 and bucket.index(i)<len(bucket)//2:
            donors.append(bucket[bucket.index(i)+len(bucket)//2])

        # The four five-cell columns with fewer internal edges gain
        # one edge each from a six-cell column.
        loans = list(zip(classes[5][4:],classes[6][:4]))
        for j,h in loans:
            if i==j:
                donors.append(h)
            elif i==h:
                donors.remove(j)
        def same(j):
            return groups[j][1]==y or groups[j][2]==z
        for j in sorted(donors,key=lambda j:not same(j))[:max(0,243-n)]:
            _,yy,zz = groups[j]
            digits = [Part((d,)) for d in range(27,243)
                      if not (y==yy and d<54 or z==zz and 54<=d<81)]
            col.grow(32+j,digits)
        assert len(col.stats)>=234
        yield col


def ordinary(q,leaves,groups):
    # Keep all inputs preceding the first U helper. Rebalance these
    # helpers using their 24 shared ancestor projections.
    typed = list(u.ordinary_columns(q,leaves,groups))
    common = []
    for col in typed:
        keep = next((j for j,refs in enumerate(col.links)
                     if any(p>=32 for _,tags in refs for p in tags)),len(col.links))
        col.links = col.links[:keep]
        col.stats = col.stats[:keep+len(col.initial)]
        col.used.intersection_update(range(32))
        direct = {0}
        for d,links in enumerate(col.links,1):
            if len(links)==1:
                k,tags = links[0]
                if k in direct and all(p<4 and v.exit is None and
                                       len(v.word)<=(2 if p==0 else 1) for p,v in tags.items()):
                    direct.add(d)
        assert len(direct)==24
        common.append(direct)
    ns = [len(col.stats)for col in typed]
    _,plans = slots(ns,[[219]*18 for _ in range(18)],240)
    for i,col in enumerate(typed):
        for j in plans[i]:
            col.grow(62+j,[Part((d,)) for d in range(243) if d not in common[j]])
    return typed


def demand(col):
    return max(0,2*(243-len(col.stats))-1)


def complete(col,donors):
    assert demand(col)<=len(donors)
    pool = iter(donors)
    while len(col.stats)<242:
        u.pair(col,next(pool),next(pool))
    if len(col.stats)==242:
        col.grow(next(pool),[Part((d,)) for d in range(1,243)])
    assert len(col.stats)==243


def columns(q,leaves,groups,active):
    result = {}
    first = list(deep(compress(groups),active))
    second = ordinary(q,leaves,groups)
    excluded = [set() for _ in second]
    free = [len(first)-demand(c) for c in second]
    for i in sorted(range(len(first)),key=lambda i:-demand(first[i])):
        col = first[i]
        # Largest needs come first. Preserve enough edges in each
        # ordinary U column for its own unpaid helper pairs.
        js = sorted(range(len(second)),key=lambda j:-free[j])[:demand(col)]
        for j in js:
            excluded[j].add(i)
            free[j] -= 1
        complete(col,[62+j for j in js])
        result[32+i] = col
    assert min(free)>=0
    for i,col in enumerate(second):
        complete(col,[32+j for j in range(len(first)) if j not in excluded[i]])
        result[62+i] = col
    assert len(result)==44 and set(result).isdisjoint(range(58,62))
    # Every inter-column label was chosen in only one direction.
    for i,col in result.items():
        used = {p for links in col.links for _,tag in links for p in tag if p>=32}
        assert used=={p for p in col.used if p>=32}
        assert all(j in result and i!=j and i not in result[j].used for j in used)
    return result
