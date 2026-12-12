"""Joint certificate for the five exceptional cubics. Run with assertions enabled."""
from f3_five_transfers import *
import f3_five_deep as ff
import f3_freeaxes_double as dd
import f3_freeaxes as fa

def panel(q,idx,ds):
    # Use no axis which can occur as a mandatory extra tag on another copy.
    z=8+idx if idx<2 else 10
    x=(h23partial(idx+1)[1] if idx<2 else G)|{z:ds[0][z]}
    excluded=set().union(*ds)-{z}
    assert len({frozenset(d)-{z} for d in ds})==len(ds)
    g=q.digits(x)
    params={p:((len(x[p].word)+2,500)if p in x and x[p].exit!=None else
               (1+len(x.get(p,ROOT).word),len(g[p])))for p in range(14)if p not in excluded}
    n,order=m.order(tuple(sorted(params.values())))
    pool=[[{}]]
    for step in order:
        p=next(k for k in params if params[k]==step)
        del params[p]
        node=x.get(p,ROOT)
        if node.exit is None:pool=q.grow(pool,x,g,[p])
        else:
            pool=old.grow(pool,p,[Part(node.word[:j])for j in range(len(node.word)+1)]+[node],[])
    assert len(pool)==n and pool[0]==[{}]
    pool=pool[:81]
    assert all(v.covers(f,x,g)for f in pool)
    # Guard the low tails explicitly on this target.
    off=low0+complement({k:w for k,w in x.items()if k<6})
    for p in range(3):
        w=x[p].word
        if x[p].exit is None:
            check(off+[{p:Part(w,d)} for d in range(2)])
    acts=[]
    for j,bank in enumerate(q.pools):
        todo=[d for d in range(81)if d>=len(bank) or not v.covers(bank[d],x,g)]
        acts.append((len(todo),j,todo))
    acts.sort()
    links=[]
    stats=m.statistics(pool,x)
    while len(stats)<81:
        k=len(stats)
        sel=sorted(range(k),key=stats.__getitem__)
        a=[acts.pop(0)]if acts[0][0]<=k else [acts.pop(),acts.pop()]
        added=[(h,{14+j:Part((d,))}) for l,j,ts in a for h,d in zip(sel,ts)]
        if len(a)==2:
            (_,j,r),(_,l,s)=a
            pairs=list(product(r[k:],s[k:]))
            assert len(pairs)<=k
            added.extend((h,{14+j:Part((d,)),14+l:Part((e,))})for h,(d,e)in zip(sel,pairs))
        stats.append((sum(stats[h][0]for h,_ in added),max(stats[h][1]+4*len(w)for h,w in added)))
        links.append(added)
    count,top=m.grouped(stats)
    print('extra quartic',idx,n,count,top,len(ds),flush=True)
    return (count*sum(2**(len(d)-1) for d in ds),top+6*max(len(d)-1 for d in ds)),(pool,links,z,ds)

def run():
    rows,debts=assemble()
    assert list(map(len,debts))==[12,12,4,8]
    q=uq.MixedPanels(rows)
    q.pools=[q.initial(x,q.digits(x))[:81] for x in rs]
    extras=[panel(q,i,debts[i])for i in (0,1,3)]
    fixed,groups,active=ff.deep_lines(rows,cap)
    cols=ff.columns(q,leaves,groups,active)
    added={}
    for j,d in enumerate(debts[2],58):
        assert 10 in d and 11 in d
        added.update(dd.repair({p:d[p].exit for p in (10,11)},2,(j,),cols))
    verify_dag(cols|added)
    us=[c.count()for c in (cols|added).values()]
    assert not q.prepare(rs,['mixed']*15)
    verify_lower(rows,q)
    quartics=q.combined()
    total,lo,hi=t.inspect(rows+guards+fixed,DEG,cap)
    short=[r for r in rows+guards+fixed if sum(DEG[p]*t.limits(p,a,cap)[0]for p,a in r.items())==3]
    # The five degree-three moduli in Section 7.3, in A,B,C order.
    cubics = {tuple(t.limits(p, r[p], cap)[0] if p in r else 0 for p in range(3))
              for r in short}
    print('Cubic exponents:', sorted(cubics), flush=True)
    assert cubics == {(1,2,0), (1,0,2), (2,0,1), (0,2,1), (0,1,2)}
    assert len(short)==5 and lo==3
    stats=us+quartics+[s for s,_ in extras]
    print('total',total+sum(n for n,h in stats),'max degree',max([hi]+[h for n,h in stats]),flush=True)
    assert total+sum(n for n,h in stats)==176021547631 and max([hi]+[h for n,h in stats])==111
    return rows+guards+fixed,q,extras,cols|added

def verify_lower(rows,q):
    low=[r for r in rows+guards if max(r)<6]
    for x in rs+leaves+[h23partial(i)[1] for i in (1,2)]+[G]:
        g=q.digits(x)
        off=low+complement(x)
        for p in range(6):
            node=x.get(p,ROOT)
            if node.exit is None:
                check(off+[{p:Part(node.word,d)} for d in range(3**DEG[p]-1)])
        for p in range(3,14):
            for d in set(range(3**DEG[p]-1))-set(g[p]):
                check(off+q.buckets[p][d])
    for x,pool,g in zip(rs,q.pools,q.active,strict=True):
        assert pool[0]==[{}] and all(v.covers(f,x,g) for f in pool)
    print('Lower projections and finite endpoints verified',flush=True)

def verify_dag(cols):
    # Distinct exponent boxes by induction on input index, including
    # groups which add a pair of helper axes in one step.
    high=DEG+(5,)*48
    edges=set()
    for j,col in cols.items():
        assert col.initial[0]==[{}]
        t.inspect([r|{j:Part((0,))} for f in col.initial for r in f],high,cap)
        oldaxes=set(p for f in col.initial for r in f for p in r)
        block=set()
        touched={}
        for k,group in enumerate(col.links,len(col.initial)):
            now=set(p for h,tag in group for p in tag)
            if now!=block:
                assert not oldaxes&now,(j,k,now)
                first=k
                block=now
                oldaxes.update(now)
                touched={}
            for h,tag in group:
                assert h<first and tag
                key=(h,tuple(sorted(tag)))
                box=tuple(t.limits(p,tag[p],cap) for p in sorted(tag))
                for box2 in touched.get(key,[]):
                    assert any(b<c or d<a for (a,b),(c,d) in zip(box,box2))
                touched.setdefault(key,[]).append(box)
        for p in oldaxes:
            if p>=32:
                assert p in cols and j!=p and (p,j) not in edges
                edges.add((j,p))
        assert len(col.links)+len(col.initial)==243
    print('Verified 48 quintic columns',len(edges),'donor pairs',flush=True)

def symbolic_rows(data):
    rows,q,extras,cols=data
    yield from rows
    for j in range(15):
        yield from q.iter_column(j)
    for index,(_, (pool,links,z,ds)) in enumerate(extras,15):
        for row in v.column_rows(index,pool,links):
            for d in ds:
                assert not (set(row)&(set(d)-{z}))
                yield row|{p:w for p,w in d.items()if p!=z or p in row}
    for label,col in cols.items():
        yield from col.rows(label)

def iter_classes(data=None):
    if data is None:data=run()
    degrees=DEG+(5,)*48
    for row in symbolic_rows(data):
        choices=[]
        for p,w in row.items():
            if w.exit is None:choices.append((w.word,))
            else:choices.append(tuple(w.word+(3**degrees[p]-1,)*j+(w.exit,)
                                       for j in range(cap(p,w.word)-len(w.word))))
        for words in product(*choices):
            yield dict(zip(row,words))

if __name__=='__main__':
    from f3_five_audit import audit
    audit()
    run()
