"""A finite covering of F_3[x] using only linear factors in degree three."""
from itertools import product
import verify_f3_eight_cubics as e
from verify_f3_eight_cubics import (m, old, Part, ROOT, Q, DEG, t, S, E,
                                    combine, cost, complement)

L = [Part((),h) for h in t.H]
ALL = tuple(range(8))
SEVEN = (0,2,3,4,5,6,7)


def regions():
    return [dict(enumerate(parts)) if type(parts)==list else parts for parts in (
        S, old.parent(1,0), [E[0],L[1],S[2]], [S[0],E[1],S[2]],
        [S[0],S[1],E[2]], old.parent(2,0), [E[0],S[1],E[2]], [S[0],E[1],E[2]])]


def shallow():
    pool=e.shallow()[:15]
    # After three single strips there remains a 6 x 6 x 6 grid.
    out=list(pool)
    rest=[]
    for p in Q:
        out.extend(combine(p,SEVEN,pool[i:]) for i in (0,7))
        rest+=combine(p,SEVEN[:1],pool[-1:])
    for p,q,ds,fs in [(3,4,(2,3,4),range(2,7)),(3,5,(5,6,7),range(2,7)),
                     (4,5,(7,),range(2,8)),(4,5,range(2,7),(7,))]:
        off=6 if p==4 and len(ds)>1 else 0
        rest.extend(r | {p:Part((),i), q:Part((),j)}
                    for (i,j),f in zip(product(ds,fs),pool[off:]) for r in f)
    return out+[rest]


def gap3():
    # Relabel A,C; the free linear axis is now A.
    conv=(2,0,1,4,5,3)
    return [[{conv[p]:Part((1,)+v.word[1:],v.exit) if p==2 else v
              for p,v in r.items()} for r in f] for f in e.double()]


def banks0():
    # The fourth and fifth columns both have two shallow letters.
    single=[]
    for a,q in ((1,3),(2,5)):
        pool=e.deep((a,))[:18]
        single.append(e.crossing(pool,[(p,SEVEN) for p in Q if p!=q]+[(q,ALL)]))
    mixed=t.low_bank([E[0],L[1],S[2]])
    for p in (5,3,4):
        ds=SEVEN if p==5 else ALL
        mixed += [combine(p,ds,mixed[i:]) for i in range(0,len(mixed)-len(ds)+1,len(ds))]
    banks=[shallow(),e.double(),mixed,*single,gap3(),e.deep((0,2)),e.deep((1,2))]
    assert list(map(len,banks))==[22,23,21,25,25,23,31,31]
    # The two intervals B_2 and E_B are replaced by the entire root arrow.
    for k in (3,7):
        pool=banks[k]
        pool.remove([{1:Part((2,))}])
        pool[pool.index([{1:E[1]}])]=[{1:L[1]}]
    # Expand the two shallow B projections to L_B.
    pool=banks[6]
    for f in ([{1:S[1]}],[{0:Part((2,)),1:S[1]}]):
        pool[pool.index(f)]=[f[0]|{1:L[1]}]
    left=[f for f in t.low_bank([E[0],S[1],E[2]])[:18] if 1 not in f[0]]
    left=left[1:3]+left[4:]
    assert len(left)==7
    pool[18:22]=[combine(1,(0,1),left[k:],S[1].word) for k in (0,2,4)]
    # Add four independently useful projections as extra rows at existing digits.
    for k in (6,7):
        pool=banks[k]
        pool.remove([{2:Part((2,))}])
        if k==6:
            pool.remove([{0:Part((2,))}])
        if k==7:
            left=[f for f in t.low_bank([S[0],E[1],E[2]])[:18] if not f[0].get(0)][1:]
            binary=[combine(0,(0,1),left[j:],S[0].word) for j in (0,2,4,6)]
            pool[16:20]=binary
        pool[:]=[pool[0]]+sorted(pool[1:],key=cost)[:26]
        pool[pool.index([{2:E[2]}])]=[{2:E[2]},{2:S[2]}]
        if k==6:
            pool[pool.index([{0:E[0]}])]=[{0:E[0]},{0:S[0]}]

        if k==7:
            pool[pool.index([{0:S[0]}])]=[{0:S[0]},{0:E[0]}]
    for k in range(6):
        pool=banks[k]
        banks[k]=[pool[0]]+sorted(pool[1:],key=cost)
    return banks


def skeleton():
    rows=[]
    for r in e.skeleton():
        if set(r)=={2,5} and r[5].exit==0:
            rows.extend(old.trim(r))
        else:
            rows.append(r)
    return rows+[{5:Part((0,8,8))}]


def hits(i,z,banks):
    target=regions()[i]
    hit=set()
    for d,f in enumerate(banks[z][1:]):
        if any(all(v==target.get(p) or
                 v.exit is None and target.get(p,ROOT).word[:len(v.word)]==v.word or
                 p<3 and v==L[p] and target.get(p) in (S[p],E[p])
                 for p,v in r.items()) for r in f):
            hit.add(d)
        if z in (3,4) and i==0 and f in e.deep((1 if z==3 else 2,))[12:14]:
            hit.add(d)
    return hit


def donors(discounts):
    banks=banks0()
    initial_banks=[pool[:] for pool in banks]
    initial=[t.arrow(i,(),range(len(pool)-1),pool[1:]) for i,pool in enumerate(banks,6)]
    edges=set()
    for i,plan in enumerate([
        [3,4,6,7,1],
        [(3,7,4),6,5],
        [(4,5),6,7,3,0,1],
        [7,6,4],
        [6,7],
        [(0,6,3),7,4],
    ]):
        pool=banks[i]
        def digits(z):
            assert (z,i) not in edges and (i,z) not in edges and i!=z
            edges.add((i,z))
            hit=hits(i,z,initial_banks)
            discounts.setdefault(i,{})[z]=hit
            return tuple(d for d in range(26) if d not in hit)

        def pair(z,ds,w,other,x,choices):
            ordered=sorted(pool,key=cost)
            n=len(ordered)
            assert len(ds)>n and len(other)>x
            f=combine(6+z,ds[:n],ordered)+combine(6+w,other[:x],choices)
            pairs=list(product(ds[n:],other[x:]))
            assert len(pairs)<=n
            f.extend(r|{6+z:Part((),a),6+w:Part((),b)}
                     for (a,b),part in zip(pairs,ordered) for r in part)
            pool.append(f)

        for step in plan:
            ordered=sorted(pool,key=cost)
            if type(step)==int:
                ds=digits(step)
                pool.append(combine(6+step,ds,ordered))
            elif len(step)==2:
                z,w=step
                pair(z,digits(z),w,digits(w),len(ordered),ordered)
            else:
                z,w,k=step
                other=digits(w)
                d1,d2=digits(z),digits(k)
                assert len(d1)==len(d2)==len(other)==25
                pair(z,d1,w,other,14,ordered)
                f=combine(6+k,d2[:23],ordered)+combine(6+w,other[:9],ordered[14:])
                a,b=d2[23:]
                f+=[r|{6+k:Part((),a if j<16 else b),6+w:Part((),other[9+j%16])}
                    for j,fam in enumerate(ordered) for r in fam]
                f+=[r|{6+k:Part((),b),6+z:Part((),d)}
                    for d,fam in zip(d1,ordered) for r in fam]
                f+=[r|{6+k:Part((),b),6+z:Part((),d),6+w:Part((),h)}
                    for (d,h),fam in zip(product(d1[23:],other[16:]),ordered) for r in fam]
                pool.append(f)
    assert all(len(pool)==27 for pool in banks)
    return banks,initial,[r for z,pool in enumerate(banks,6) for r in t.arrow(z,(),range(26),pool[1:])]

def fill7(rows,mods):
    def moduli(row):
        return old.keys_of(tuple((p,*t.limits(p,row[p],m.cap)) for p in sorted(row)))
    occupied={k for r in rows if sum(p>=6 for p in r)<=2 for k in moduli(r)}
    projections=t.low_bank(E)
    def active(z):
        return sorted(set(range(26))-{r[z].exit for r in rows if z in r and r[z].exit!=None and
            all(p==z or p<3 and (v==E[p] or v==L[p] or v==Part((2,))) for p,v in r.items())})
    ds={z:active(z) for z in range(6,14)}
    for j,z,yy in [(3,13,range(3,8)),(4,12,range(3,8)),(5,9,range(3,6)),(5,10,range(6,8))]:
        low=projections+[t.attach(f,3,Part((),j)) for f in projections]
        pool=[]
        rest=[]
        for aux in (None,4,5,(4,5),*range(6,14)):
            if aux==z: continue
            marker={z:Part((),0)}
            if aux is not None:
                for p in (aux if type(aux)==tuple else (aux,)):marker[p]=Part((),0)
            free=[f for f in low if all(occupied.isdisjoint(moduli(r|marker)) for r in f)
                  and (aux is not None or all(f))]
            if aux is None:
                pool.extend(free)
            else:
                if aux==(4,5):
                    pairs=list(product(yy,range(3,8)))
                    for i in range(0,len(free)-len(pairs)+1,len(pairs)):
                        pool.append([r|{4:Part((),a),5:Part((),b)}
                                     for (a,b),f in zip(pairs,free[i:]) for r in f])
                    (u,x),(v,y)=rest
                    pairs2=list(product(u,v))
                    k=len(free)//len(pairs)*len(pairs)
                    if len(pairs2)<=len(free)-k:
                        pool.append(x+y+[r|{4:Part((),a),5:Part((),b)}
                                    for (a,b),f in zip(pairs2,free[k:]) for r in f])
                    continue
                digits=yy if aux==4 else range(3,8) if aux==5 else ds[aux]
                k=len(digits)
                if aux in (4,5):
                    n=len(free)%k
                    rest.append((digits[n:],combine(aux,digits[:n],free[len(free)-n:])))
                pool.extend(t.arrow(aux,(),digits,free[i:i+k]) for i in range(0,len(free)-k+1,k))
        print(j,z-6,len(pool),len(ds[z]))
        if len(pool)>=len(ds[z]):
            added=t.arrow(z,(),ds[z],pool[:len(ds[z])])
            for r in added:
                occupied.update(moduli(r))
            mods.append((j,z,added,ds,yy))
            rows.extend(added)
        else:
            raise ValueError('not enough available projections')
    return rows

def audit(banks,initial,discounts,base,mods):
    low=[r for r in base if max(r)<6]+list(m.panels())
    def check(rows):
        return t.check_finite_union(rows,DEG[:6],m.cap)
    all_deep=[dict(enumerate(E))|{3:Part((),j)} for j in range(3,6)]
    assert check(low+regions()+all_deep)==43
    assert len(mods)==4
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
    assert [(j,z,tuple(yy)) for j,z,_,_,yy in mods]==[
        (3,13,(3,4,5,6,7)),(4,12,(3,4,5,6,7)),(5,9,(3,4,5)),(5,10,(6,7))]
    src=base+[r for block in initial for r in block]
    for j,z,added,ds,yy in mods:
        # First verify that the excluded Q2,Q3 exits and T digits are covered.
        block=all_deep[j-3]
        off=low+complement(block)
        for p in (4,5):
            for d in range(3):
                check(off+complement({p:Part((),d)}))
        for p,digits in ds.items():
            for d in set(range(26))-set(digits):
                proj=[{q:v for q,v in r.items() if q!=p} for r in src if
                      r.get(p)==Part((),d) and all(q==p or q<6 for q in r)]
                check(off+proj)
        off=off+[{4:Part((),d)} for d in range(3,8) if d not in yy]
        for d in ds[z]:
            f=[r for r in added if r.get(z)==Part((),d)]
            aux={p for r in f for p in r if p>=6 and p!=z}
            assert len(aux)<=1
            for digit in ds[next(iter(aux))] if aux else [None]:
                proj=[{p:v for p,v in r.items() if p<6} for r in f
                      if all(p<6 or p==z or v==Part((),digit) for p,v in r.items())]
                if {} not in proj:check(off+proj)
    print("all deep ok")

def build(check=False):
    discounts = {}
    banks, initial, modules = donors(discounts)
    mods = []
    base = skeleton()
    rows = fill7(base+modules, mods)
    if check:
        audit(banks, initial, discounts, base, mods)
    targets = [s for block,p in zip(m.panels(),m.AXES,strict=True)
               for s in m.split(block,p)]
    return rows, targets



HELP=(
    (), (0,11,9,13,12), (0,1,10,9,14), (9,0), (3,9,0,1,2), (4,3,0,1,9),
    (8,(12,13),14,2,3,0), (6,(12,13),14,1,4,9), (7,(12,13),14,2,5,9),
    (), (9,1,15,12,17), (10,9,2,14,12), (9,0), (14,10,15),
    (12,16,9,10,17), (14,11,12), (17,15,9,12,11), (15,11,12,13,9),
)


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
        for step in helpers:
            group=step if type(step)==tuple else (step,)
            chosen=sorted(range(len(stats)),key=stats.__getitem__)
            last=[]
            more=[]
            for j in group:
                assert i!=j and (j,i) not in edges and (i,j) not in edges
                edges.add((i,j))
                active=sorted(set(range(81))-m.spill(pools[j],target))
                assert all(14+j not in r for f in pool for r in f)
                assert len(stats)<81
                if len(group)==1:
                    assert 0<len(active)<=len(stats)
                else:
                    assert len(active)>len(stats)
                    last.append(active[len(stats):])
                more.extend((k,{14+j:Part((d,))}) for d,k in zip(active,chosen))
            if len(group)==2:
                x,y=group
                pairs=list(product(*last))
                assert len(pairs)<=len(chosen)
                more.extend((k,{14+x:Part((a,)),14+y:Part((b,))})
                            for (a,b),k in zip(pairs,chosen))
            pool.append([r|tag for k,tag in more for r in pool[k]])
            stats.append((sum(stats[k][0] for k,_ in more),
                          max(stats[k][1]+4*len(tag) for k,tag in more)))
        assert len(pool)==81
        yield [r | {14+i:Part((d,))} for d,f in enumerate(pool) for r in f], m.grouped(stats)
    assert len(edges)==76


def verify():
    rows,targets=build(True)
    tails=m.guards(targets)
    total,lo,hi=t.inspect(rows+tails,cutoff=m.cap)
    small = [r for r in rows if sum(DEG[p]*t.limits(p,v,m.cap)[0]
                                    for p,v in r.items())==3]
    assert (total,lo,hi)==(5283273,3,60)
    assert len(small)==7
    expected={(1,1,1)}
    expected.update((i,j,3-i-j) for i in range(3) for j in range(3)
                    if {i,j,3-i-j}=={0,1,2})
    assert {tuple(t.limits(p,r.get(p,ROOT),m.cap)[0] for p in range(3))
            for r in small}==expected
    for column,(count,degree) in quartics(rows,targets):
        assert cost(column)==count
        assert max(sum(DEG[p]*t.limits(p,v,m.cap)[1] for p,v in r.items())
                   for r in column)==degree
        hi=max(hi,degree)
        total+=count
        print(count,degree,flush=True)
    assert (total,lo,hi)==(82554005,3,73)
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
