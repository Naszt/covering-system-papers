"""Alternative 45- or 44-U version of f3_freeaxes_quintics.

Retains all 15 active quartic columns and the same low proof.
U labels numbered 59, 60, 61 are entirely unused. With saved=4,
label 58 is free too.
"""
from itertools import product
import f3_freeaxes_quintics as u
from f3_freeaxes import Part, m


def compress(groups,saved=3):
    # Combine adjacent triples on the same Y,Z. Avoid the last Z slice
    # in the 44-column version to preserve five matching donors.
    assert saved in (3,4)
    done = 0
    out = []
    for xs,y,z in groups:
        if len(xs)==3 and done<saved and (saved==3 or z!=7) and out and out[-1][1:]==(y,z):
            prev,_,_ = out.pop()
            assert prev+xs==tuple(range(6))
            out.append((prev+xs,y,z))
            done+=1
        else:
            out.append((xs,y,z))
    assert len(out)==30-saved
    return out


def circle(bucket,i):
    return [bucket[(bucket.index(i)+j)%len(bucket)] for j in range(1,(len(bucket)+1)//2)]


def deep(groups,active):
    classes = {k:[i for i,(xs,y,z) in enumerate(groups) if len(xs)==k]
               for k in range(3,7)}
    assert list(map(len,classes.values())) in ([10,6,8,3],[8,6,8,4])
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
        assert len(col.stats)==n
        k = len(xs)
        assert n>={3:241,4:226,5:217,6:211}[k]
        donors = [j for j,(ds,_,_) in enumerate(groups) if len(ds)<k]+circle(classes[k],i)
        if len(groups)==26:
            bucket = classes[k]
            if bucket.index(i)<len(bucket)//2:
                donors.append(bucket[bucket.index(i)+len(bucket)//2])

        def same(j):
            return groups[j][1]==y or groups[j][2]==z
        for j in sorted(donors,key=lambda j:not same(j))[:243-n]:
            _,yy,zz = groups[j]
            digits = [Part((d,)) for d in range(27,243)
                      if not (y==yy and d<54 or z==zz and 54<=d<81)]
            col.grow(32+j,digits)
        assert len(col.stats)>=(236 if len(groups)==27 else 234)
        yield col


def ordinary(q,leaves,original):
    # Reuse exactly the lower and clockwise constructions. Remove their
    # final EEE helpers, which will be assigned jointly below.
    for col in u.ordinary_columns(q,leaves,original):
        keep = next((j for j,refs in enumerate(col.links)
                     if any(32<=p<62 for _,tags in refs for p in tags)),len(col.links))
        col.links = col.links[:keep]
        col.stats = col.stats[:keep+len(col.initial)]
        col.used.difference_update(range(32,62))
        assert len(col.stats)>=236
        yield col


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


def columns(q,leaves,groups,active,saved=3):
    result = {}
    first = list(deep(compress(groups,saved),active))
    second = list(ordinary(q,leaves,groups))
    excluded = [set() for _ in second]
    free = [len(first)-demand(c) for c in second]
    pos = 0
    order = range(len(first))
    if saved==4:
        order = sorted(order,key=lambda i:-demand(first[i]))
    for i in order:
        col = first[i]
        if saved==3:
            js = [(pos+j)%18 for j in range(demand(col))]
        else:
            # Largest needs come first. Preserve enough edges in each
            # ordinary U column for its own unpaid helper pairs.
            js = sorted(range(len(second)),key=lambda j:-free[j])[:demand(col)]
        assert len(js)==len(set(js))
        pos += len(js)
        for j in js:
            excluded[j].add(i)
            free[j] -= 1
        complete(col,[62+j for j in js])
        result[32+i] = col
    assert min(free)>=0
    for i,col in enumerate(second):
        complete(col,[32+j for j in range(len(first)) if j not in excluded[i]])
        result[62+i] = col
    assert len(result)==48-saved and set(result).isdisjoint(range(62-saved,62))
    # Every inter-column label was chosen in only one direction.
    for i,col in result.items():
        used = {p for links in col.links for _,tag in links for p in tag if p>=32}
        assert used=={p for p in col.used if p>=32}
        assert all(j in result and i!=j and i not in result[j].used for j in used)
    return result


def test():
    import f3_five_quadratics as b
    rows = u.rewire(b.base+[r for i,pool in enumerate(b.b5(),6)
                            for r in u.t.arrow(i,(),range(len(pool)-1),pool[1:])])
    rs,leaves = u.targets()
    q = u.MixedPanels(rows)
    q.pools = [q.initial(x,q.digits(x))[:81] for x in rs]
    _,groups,active = u.deep_lines(rows,scarce=True,cutoff=b.cap)
    for saved in (3,4):
        cols = columns(q,leaves,groups,active,saved=saved)
        stats = [col.count() for col in cols.values()]
        print(len(cols),sum(n for n,h in stats),max(h for n,h in stats))


if __name__=='__main__':
    test()
