"""Local repair on A20 B0 C0, A20 B0 C1 or A20 B0 C(2;0).

Two T root exits are fixed. All used R columns have unit input zero.
The fresh U labels never serve as donors to the earlier construction.
"""
from itertools import product

from f3_freeaxes import Part, ROOT
import f3_freeaxes_quintics as u


def targets(cubics,c):
    assert len(cubics)==2 and all(6<=p<14 and d in range(26) for p,d in cubics.items())
    x = {p:Part((),d) for p,d in cubics.items()}
    if c in (0,1):
        return [x|{0:Part((2,0)),1:Part((0,),d),2:Part((c,))} for d in (0,1)]
    assert c==2
    return [x|{0:Part((2,0)),1:Part((0,)),2:Part((2,),0)}]


def first(x,c):
    i,j = sorted(p for p in x if p>=6)
    rest = [p for p in range(6,14) if p not in (i,j)]
    r,s = (2,1) if c==2 else (1,2)
    # Three direct projections at r, then 2, 3+1/2, 2, 2+1/2.
    col = u.Column([[{}]])
    for p in (r,i,0,j,s):
        n = len(col.stats)
        node = x[p]
        w = node.word
        for d in range(1,len(w)+1):
            for k in range(n):
                col.add([(k,{p:Part(w[:d])})])
        if node.exit is not None:
            for k in range(n):
                col.add([(k,{p:node})])
        else:
            for k in range(0,n-1,2):
                col.add([(k,{p:Part(w,0)}),(k+1,{p:Part(w,1)})])
    assert len(col.stats)==105
    for p in (14,*rest[:2],3,4,5,*range(15,32),*rest[2:]):
        if p>=14:
            labels = [Part((d,)) for d in range(1,81)]
        else:
            labels = [Part((),d) for d in range(8 if p<6 else 26)]
        col.grow(p,labels)
    assert len(col.stats)==226
    return col


def b0_digit(col):
    assert col.initial==[[{}]]
    for d,links in enumerate(col.links,1):
        if links==((0,{1:Part((0,))}),):
            return d
    raise AssertionError('missing B0 projection')


def initial_pair(col,donors):
    # The two ordinary U columns both cover B0 at one further digit.
    order = sorted(range(226),key=col.stats.__getitem__)
    tags = []
    last = []
    for p in (62,63):
        skip = b0_digit(donors[p])
        ds = [d for d in range(1,243) if d!=skip]
        tags.extend((k,{p:Part((d,))}) for k,d in zip(order,ds))
        last.append(ds[226:])
        col.used.add(p)
    assert len(last[0])*len(last[1])==225
    tags.extend((k,{62:Part((a,)),63:Part((b,))})
                for k,(a,b) in zip(order,product(*last)))
    col.add(tags)


def repair(cubics,c,labels,donors):
    """For c=0 or 1 use two labels. For c=2 use one on C(2;0)."""
    assert len(set(labels))==len(labels) and all(32<=p<80 and p not in donors for p in labels)
    usable = [p for p,col in donors.items() if p not in (62,63) and col.initial[0]==[{}]]
    assert len(usable)>=32
    result = {}
    for label,x in zip(labels,targets(cubics,c),strict=True):
        col = first(x,c)
        initial_pair(col,donors)
        for p,q in zip(usable[:32:2],usable[1:32:2]):
            u.pair(col,p,q)
        assert len(col.stats)==243
        assert all(label not in d.used for d in donors.values())
        result[label] = col
    return result


def test():
    import f3_five_quadratics as b
    import f3_freeaxes_extra as ex
    rows = u.rewire(b.base+[r for i,pool in enumerate(b.b5(),6)
                            for r in u.t.arrow(i,(),range(len(pool)-1),pool[1:])])
    rs,leaves = u.targets()
    low = [r for r in rows if max(r)<6]+u.m.guards(rs+leaves)
    q = u.MixedPanels(rows)
    q.pools = [q.initial(x,q.digits(x))[:81] for x in rs]
    _,groups,active = u.deep_lines(rows,scarce=True,cutoff=b.cap)
    donors = ex.columns(q,leaves,groups,active,saved=4)
    for c in (0,1,2):
        cubics = {10:0,12:0}
        labels = [58] if c==2 else [58,59]
        for x in targets(cubics,c):
            for p in range(14):
                w = x.get(p,ROOT).word
                if x.get(p,ROOT).exit is not None:
                    if p!=1:
                        continue
                guard = {p:Part(w+(3**u.DEG[p]-1,)*(u.m.cap(p,w)-len(w)))}
                if guard not in rows+low:
                    assert p<3
                    u.t.check_finite_union(low+u.v.complement(guard),u.DEG[:6],b.cap)
        cols = repair(cubics,c,labels,donors)
        print(c,[col.count() for col in cols.values()])


if __name__=='__main__':
    test()
