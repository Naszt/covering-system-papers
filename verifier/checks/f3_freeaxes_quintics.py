"""Exploratory displacement of a D1 column in the five-cubic model.

This checks local constructions, not the unfinished eight T columns.
Indices 14 through 28 are active R columns. The three further R
columns contribute only their unit inputs, which may be extended.
All 48 quintics use actual digits 0 through 242, never an infinite tail.
"""
from itertools import product

from f3_freeaxes import Panels, Part, ROOT, DEG, Q, covers, t, m, old
import verify_f3_six_cubics as v


def rewire(rows):
    """Retain all old deeper terms of A(0;1) B0 X(;4)."""
    loan = {1:Part((0,)), 0:Part((0,),1), 3:Part((),4)}
    removed = [
        loan,
        {0:v.E[0], 1:v.E[1], 3:Part((),1)},
        {0:v.E[0], 1:v.E[1], 2:Part((2,)), 3:Part((),0)},
        {0:v.E[0], 1:v.E[1], 2:v.E[2], 3:Part((),2)},
    ]
    result = list(rows)
    for row in removed:
        result.remove(row)
    result.extend(old.trim(loan))
    result.extend([
        {0:Part((0,2)), 1:Part((0,)), 3:Part((0,))},
        {0:Part((0,1)), 1:Part((0,),1), 3:Part((4,))},
        {0:Part((0,1)), 1:Part((0,),0), 2:Part((),0), 3:Part((4,))},
    ])
    return result


def targets():
    panels = list(m.panels())
    targets = [x for y,p in zip(panels[:3],(2,1,0)) for x in m.split(y,p)]
    targets.extend(x for y in panels[3:] for x in list(m.split(y,0))[:2])
    ordinary = targets.pop(9)
    assert ordinary == {0:Part((0,0)), 1:Part((0,)), 2:Part((0,)), 3:Part((0,))}
    targets.append({0:Part((0,1)), 1:Part((0,),0), 2:Part((),1), 3:Part((4,))})
    leaves = [ordinary | {0:Part((0,0),a), 1:Part((0,b)), 2:Part((0,c))}
              for b,c,a in product(range(3),range(3),range(2))]
    return targets, leaves


class MixedPanels(Panels):
    def initial(self,x,g,style='mixed'):
        # An already fixed ray contributes its own projection in addition
        # to its ancestors. The dummy width 500 never gives another group.
        params = {p:((len(x[p].word)+2,500) if p in x and x[p].exit is not None
                     else (1+len(x.get(p,ROOT).word),len(g[p]))) for p in range(14)}
        n,order = m.order(tuple(sorted(params.values())))
        pool = [[{}]]
        for step in order:
            p = next(k for k in params if params[k]==step)
            del params[p]
            node = x.get(p,ROOT)
            if node.exit is None:
                pool = self.grow(pool,x,g,[p])
            else:
                assert len(pool)<500
                ancestors = [Part(node.word[:j]) for j in range(len(node.word)+1)]
                pool = old.grow(pool,p,ancestors+[node],[])
        assert len(pool)==n
        return pool


def deep_ancestors(a):
    # Pure rays L(222;H_p) in the lower family cover later exits.
    choices = []
    for p,k in enumerate(a):
        choices.append(([{}], [{p:Part((2,))}],
                        [{p:Part((2,)*d+(v.H[p],))} for d in (1,2)])[k])
    return [x|y|z for x,y,z in product(*choices)]


def projection_index(rows,cutoff):
    """Conservative collision test for exponents 0, 1, and at least 2."""
    taken = {}
    for row in rows:
        hi = frozenset(p for p in row if p>=3)
        if any(t.limits(p,row[p],cutoff)[0]>2 for p in hi):
            continue
        choices = []
        for p in range(3):
            a,b = t.limits(p,row.get(p,ROOT),cutoff)
            choices.append(range(min(2,a),min(2,b)+1))
        taken.setdefault(hi,set()).update(product(*choices))
    return taken


def deep_lines(rows,extra=(),scarce=False,cutoff=v.cap):
    """Settle full lines, then reduce to 30 quintic columns.

    An extra (x,y,z) allows the corresponding original low term on
    x=6 or x=7 to be reassigned. Returns symbolic rows and U targets.
    """
    counts = projection_index(rows,cutoff)
    active = v.active(rows)
    low = [r for r in rows if max(r)<6]
    deep = dict(enumerate(v.E))
    off = low+v.complement(deep)

    def check(more):
        return t.check_finite_union(off+more,DEG[:6],cutoff)

    for p in (4,5):
        for d in range(3):
            check(v.complement({p:Part((),d)}))
    for z,ds in active.items():
        assert {z:Part((26,26))} in rows
        for d in set(range(26))-set(ds):
            check([{p:w for p,w in r.items() if p!=z} for r in rows
                   if r.get(z)==Part((),d) and all(p==z or p<6 for p in r)])

    def cell(ds):
        return {p:Part((),d) for p,d in zip(Q,ds) if d is not None}

    def available(keys):
        used = counts.get(frozenset(keys),set())
        return [a for a in product(range(3),repeat=3) if a not in used]

    def cubic(z,ds):
        fixed = cell(ds)
        free = available((z,*fixed))
        assert len(free)>=len(active[z]), (z,ds,len(free),len(active[z]))
        inputs = [[r|fixed for r in deep_ancestors(a)] for a in free[:len(active[z])]]
        return t.arrow(z,(),active[z],inputs)

    direct = available((4,5))
    assert len(direct)>=3
    labels = [(7,7),(7,6),(6,7),(6,6)]
    fixed = [r|cell((None,y,z)) for yz,a in zip(labels,direct[:3])
             for y,z in [yz] for r in deep_ancestors(a)]
    fixed += cubic(8,(0,3,None))
    fixed += cubic(9,(1,None,3))
    if scarce:
        assert not extra
        a = available((3,4))[0]
        fixed.extend(r|cell((2,4,None)) for r in deep_ancestors(a))
        assigned = {}
        for y,z in product(range(3,8),repeat=2):
            if (y,z) not in labels[:3]:
                assigned[y,z] = [x for x in range(6) if not
                    (x==0 and y==3 or x==1 and z==3 or x==2 and y==4)]
        one = [yz for yz,xs in assigned.items() if len(xs)==5]
        assert len(one)==11
        proxies = [(0,3,None),(1,None,3)]
        for yz,p in zip(one[:4]+[(5,5)],(6,8,9,12,13),strict=True):
            ds = (assigned[yz].pop(),*yz)
            fixed.extend(cubic(p,ds))
            proxies.append(ds)
        groups = []
        for yz,xs in assigned.items():
            if len(xs)==6:
                groups.extend([(tuple(xs[:3]),*yz),(tuple(xs[3:]),*yz)])
            else:
                groups.append((tuple(xs),*yz))
        assert len(groups)==30
        cells = [cell((x,y,z)) for xs,y,z in groups for x in xs]
        check([r for r in fixed if max(r)<6]+[cell(ds) for ds in proxies]+cells)
        return fixed,groups,active
    fixed += cubic(10,(None,6,6))
    fixed += cubic(10,(2,None,3))
    # Each of the nine columns y=3 or z=3 now loses three cells.
    singles = [(x,y,z) for y,z in product(range(3,8),repeat=2)
               for x in range(3) if (y==3 or z==3) and not
               (x==0 and y==3 or x in (1,2) and z==3)]
    more = [(4,4),(4,5),(5,4)]
    singles += [(x,y,z) for y,z in more for x in range(3)]
    assert len(singles)==21
    direct = available(Q)
    assert len(direct)>=17
    fixed += [r|cell(ds) for ds,a in zip(singles,direct[:17]) for r in deep_ancestors(a)]
    for ds,z in zip(singles[17:],(6,8,9,10),strict=True):
        fixed += cubic(z,ds)

    groups = []
    for y,z in product(range(3,8),repeat=2):
        if (y,z) in labels:
            continue
        if y!=3 and z!=3 and (y,z) not in more:
            groups.append(((0,1,2),y,z))
        additions = tuple(i for i,j,k in extra if j==y and k==z)
        assert len(additions)<=1
        groups.append(((3,4,5)+additions,y,z))
    assert len(groups)==30 and sum(len(xs)-3 for xs,y,z in groups)==len(extra)
    cells = [cell((x,y,z)) for xs,y,z in groups for x in xs]
    # Check all lines on the six-axis quotient, removing each proven
    # cubic line by its target before taking the union.
    proxy = [cell(ds) for ds in [(None,6,6),(0,3,None),(1,None,3),(2,None,3)]
             + singles[17:]]
    check([r for r in fixed if max(r)<6]+proxy+cells)
    return fixed,groups,active


class Column:
    """DAG of inputs. A leaf is a family and a link adds fresh labels."""
    def __init__(self,initial):
        self.initial = initial
        self.links = []
        self.stats = [(sum(t.size(r,v.cap) for r in f),
                       max(sum(DEG[p]*t.limits(p,w,v.cap)[1] for p,w in r.items())
                           for r in f)) for f in initial]
        self.used = set()

    def add(self,refs):
        refs = tuple(refs)
        self.links.append(refs)
        self.stats.append((sum(self.stats[k][0] * t.size(tags,v.cap)
                               for k,tags in refs),
                           max(self.stats[k][1] + sum((5 if p>=32 else DEG[p]) *
                               t.limits(p,w,v.cap)[1] for p,w in tags.items())
                               for k,tags in refs)))

    def grow(self,p,labels):
        assert p not in self.used
        self.used.add(p)
        bycost = sorted(range(len(self.stats)),key=self.stats.__getitem__)
        width = len(labels)
        for start in range(0,len(bycost)-width+1,width):
            if len(self.stats)>=243:
                break
            self.add((k,{p:d}) for k,d in zip(bycost[start:],labels))

    def rows(self,label):
        def inputs(d):
            if d<len(self.initial):
                yield from self.initial[d]
            else:
                for k,tags in self.links[d-len(self.initial)]:
                    assert k<d
                    for row in inputs(k):
                        assert row.keys().isdisjoint(tags)
                        yield row|tags
        assert len(self.stats)==243
        for d in range(243):
            for row in inputs(d):
                assert label not in row
                yield row|{label:Part((d,))}

    def count(self):
        assert len(self.stats)==243
        return sum(n for n,h in self.stats),5+max(h for n,h in self.stats)


def deep_columns(groups,active):
    # Every R has its universal input at digit zero.
    regular = [i for i,(xs,y,z) in enumerate(groups) if len(xs)<=3]
    quads = [i for i,(xs,y,z) in enumerate(groups) if len(xs)==4]
    quints = [i for i,(xs,y,z) in enumerate(groups) if len(xs)==5]
    assert len(regular)>=16 and len(quints)<=8
    def cyclic(bucket,i):
        return [bucket[(bucket.index(i)+j)%len(bucket)]
                for j in range(1,(len(bucket)+1)//2)]
    allowed = {p:tuple(Part((),d) for d in ds) for p,ds in active.items()}
    allowed.update({p:tuple(Part((d,)) for d in range(1,81)) for p in range(14,32)})
    for i,(xs,y,z) in enumerate(groups):
        basic = [f for tag in ({},{4:Part((),y)},{5:Part((),z)},
                              {4:Part((),y),5:Part((),z)})
                 for a in product(range(3),repeat=3)
                 for f in [[r|tag for r in deep_ancestors(a)]]]
        assert len(basic)==108 and basic[0]==[{}]
        # The first 27 inputs are universal on EEE, before adding Y or Z.
        initial = basic + [t.arrow(3,(),xs,basic[k:k+len(xs)])
                           for k in range(0,108-len(xs)+1,len(xs))]
        col = Column(initial)
        todo = dict(allowed)
        n,seq = m.order(tuple(sorted([(len(initial),500)]+[(1,len(ds))
                                                          for ds in todo.values()])))
        assert seq[0]==(len(initial),500)
        for _,w in seq[1:]:
            p = next(k for k in todo if len(todo[k])==w)
            col.grow(p,todo.pop(p))
        assert len(col.stats)==min(n,243)
        if i in regular:
            donors = cyclic(regular,i)
        elif i in quads:
            donors = regular+cyclic(quads,i)
        else:
            donors = regular+quads+cyclic(quints,i)
        for j in donors[:243-len(col.stats)]:
            col.grow(32+j,tuple(Part((d,)) for d in range(27,243)))
        if len(col.stats)<243:
            # Three ordinary U's 0, 1, 6 do not use any quintuples.
            assert i in quints and len(col.stats)>=241
            if len(col.stats)==241:
                pair(col,62,63)
            col.grow(68,tuple(Part((d,)) for d in range(1,243)))
        assert len(col.stats)==243
        yield col


def pair(col,p,q):
    n = 227
    assert len(col.stats)>=n and p!=q and p not in col.used and q not in col.used
    col.used.update((p,q))
    chosen = sorted(range(len(col.stats)),key=col.stats.__getitem__)[:n]
    links = [(k,{j:Part((d,))}) for j in (p,q) for d,k in enumerate(chosen,1)]
    last = range(n+1,243)
    assert len(last)**2<=n
    links.extend((k,{p:Part((a,)),q:Part((b,))})
                 for k,(a,b) in zip(chosen,product(last,repeat=2)))
    col.add(links)


def ordinary_columns(q,leaves,groups):
    seeds = []
    common = []
    for i,x in enumerate(leaves):
        g = q.digits(x)
        col = Column([[{}]])
        shared = {0}
        params = {p:((len(x[p].word)+2,500) if p in x and x[p].exit is not None
                     else (1+len(x.get(p,ROOT).word),len(g[p]))) for p in range(14)}
        expected,steps = m.order(tuple(sorted(params.values())))
        for step in steps:
            p = next(k for k in params if params[k]==step)
            del params[p]
            node = x.get(p,ROOT)
            w = node.word
            base = len(col.stats)
            # Distinct ancestors never share the deeper ray exponents.
            shared.update({k+d*base for k in shared
                           for d in range(1,min(len(w),2 if p==0 else 1)+1)})
            for d in range(1,len(w)+1):
                for k in range(base):
                    col.add([(k,{p:Part(w[:d])})])
            if node.exit is not None:
                for k in range(base):
                    col.add([(k,{p:node})])
                continue
            width = len(g[p])
            order = sorted(range(base),key=col.stats.__getitem__)
            for a in range(0,base-width+1,width):
                col.add((k,{p:Part(w,d)}) for k,d in zip(order[a:],g[p]))
        assert len(col.stats)==expected
        assert len(shared)==24
        common.append(shared)
        allowed = {}
        for j in range(18):
            pool = q.pools[j][:46] if j<len(q.pools) else [[{}]]
            assert pool[0]==[{}]
            covered = {d for d,f in enumerate(pool) if covers(f,x,g)}
            allowed[14+j] = tuple(Part((d,)) for d in range(81) if d not in covered)
        for p,labels in sorted(allowed.items(),key=lambda a:-len(a[1])):
            col.grow(p,labels)
        assert len(col.stats)>=227
        seeds.append(col)
    for i,col in enumerate(seeds):
        # The first two fixed A digits, B0, C0 and X0 give 24 ancestor
        # projections common to all 18 targets. Eight clockwise neighbors
        # never use the same unordered pair in both directions.
        for k in range(1,9):
            if len(col.stats)==243:
                break
            j = (i+k)%18
            col.grow(62+j,[Part((d,)) for d in range(243) if d not in common[j]])
        # A pair of EEE donor columns has a unit at zero. Cover the two
        # long strips, then pay all remaining pairs with double tags.
        donors = [32+j for j,(xs,_,_) in enumerate(groups)
                  if i not in (0,1,6) or len(xs)<5]
        assert col.stats[0]==(1,0)
        for p,r in zip(donors[::2],donors[1::2]):
            if len(col.stats)==243:
                break
            pair(col,p,r)
        assert len(col.stats)==243
        yield col


def run():
    import f3_five_quadratics as b
    banks = b.b5()
    rows = rewire(b.base+[r for i,col in enumerate(banks,6)
                          for r in t.arrow(i,(),range(len(col)-1),col[1:])])
    rs,leaves = targets()
    guards = m.guards(rs+leaves)
    low = [r for r in rows+guards if max(r)<6]+rs+leaves
    # Check initial T inputs only. Completing their own donor graph
    # remains a separate obligation in the five-cubic model.
    deep = dict(enumerate(v.E))
    assert b.check(low+[deep]+[x for g in b.goals5() for x in g])
    for group,col in zip(b.goals5(),banks):
        for x in group:
            off = low+v.complement(x)
            for f in col:
                if {} not in f:
                    b.check(off+f)
    fixed,groups,active = deep_lines(rows,scarce=True,cutoff=b.cap)
    t.inspect(rows+guards+fixed,DEG,b.cap)
    q = MixedPanels(rows)
    assert not q.prepare(rs,['mixed']*len(rs))
    stats = q.combined()
    print("R",len(rs),sum(n for n,h in stats),max(h for n,h in stats),flush=True)
    print("helpers",q.invites,flush=True)
    tallies = [col.count() for col in deep_columns(groups,active)]
    tallies += [col.count() for col in ordinary_columns(q,leaves,groups)]
    print("U",len(tallies),sum(n for n,h in tallies),max(h for n,h in tallies))


if __name__=='__main__':
    run()
