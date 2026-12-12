"""Finite replacements for the threshold-four problem over F_3[x]."""

from collections import Counter
from functools import cache
from itertools import product, combinations
from math import prod
from fractions import Fraction as F
import verify_f3_degree_three as t

DEG = t.DEG+(4,)*18


def cutoff(p,word):
    return 2 if p>=3 else t.cap(p,word)+1


def h_modules(relaxed=None):
    rows=[]
    s=[t.Part((h,)) for h in t.H]
    deep=[t.Part((2,),h) for h in t.H]
    targets=[[t.Part((t.H[0],),j),*s[1:]] for j in range(2)]
    targets += [[deep[p] if p in axes else s[p] for p in range(3)]
                for n in (1,2) for axes in combinations(range(3),n)]
    for z,target in enumerate(targets,6):
        pool=t.low_bank(target)
        def exit_count(q,v):
            return 8 if target[v]==deep[v] else 7 if q==relaxed else 6
        for q,(_,_,v,_,_) in sorted(zip(t.Q,t.PAIR),key=lambda item:exit_count(item[0],item[1][2])):
            digits=tuple(range(8)) if exit_count(q,v)==8 else (0,2,3,4,5,6,7) if q==relaxed else tuple(range(2,8))
            width=len(digits)
            pool += [t.arrow(q,(),digits,pool[k:k+width]) for k in range(0,len(pool)-width+1,width)]
        pool=sorted((f for f in pool if all(f)),key=lambda f:sum(t.size(r,cutoff) for r in f))
        assert len(pool)>=26
        rows.extend(t.arrow(z,(),range(26),pool[:26]))
    return rows


def base(relaxed=None):
    native, body = t.pairs_and_triple()
    rows = list(native[:-3])
    for i,(q,(u,a,v,b,w)) in enumerate(zip(t.Q,t.PAIR)):
        rows.append({u:t.Part((),a),v:t.Part((2,2,b))})
        rows.append({v:t.Part((2,2,2),b)})
        old = [r for r in body if q in r]
        for r in old:
            if r[q].exit==2:
                continue
            if r[q].exit==1:
                # Put the cheap W exit opposite the common shallow triple.
                r = r | {w:t.Part((),(1-t.H[w]) if len(r)==2 else t.H[w])}
            rows.append(r)
        rows += [{k:v for k,v in r.items() if k!=q} |
                 {t.Q[(i+1)%3]:r[q],q:t.Part((),2)} for r in old]
    rows.extend(h_modules(relaxed))
    rows.extend({p:t.Part((8,8))} for p in t.Q)
    rows.extend({p:t.Part((26,26))} for p in range(6,14))
    for u,_,p,_,_ in t.PAIR:
        for j in range(3):
            rows.append({p:t.Part((2,)*(j+4)),u:t.Part((j,))})
        for w in ((0,),(1,),(2,t.H[p])):
            rows.append({p:t.Part(w+(2,)*(cutoff(p,w)-len(w)))})
    occupied={k for r in rows for k in moduli(r)}
    projections=[]
    for choices in product(*( (t.ROOT,t.Part((2,)),t.Part((2,),h)) for h in t.H)):
        r={p:v for p,v in enumerate(choices) if v!=t.ROOT}
        projections.append([r])
    for q in t.Q:
        usable=[f for f in projections if
                sum(t.DEG[p]*t.limits(p,v,cutoff)[0] for p,v in f[0].items())>=2
                and occupied.isdisjoint(moduli(f[0]|{q:t.Part((),0)}))]
        assert len(usable)==3
        rows.extend(t.arrow(q,(),range(3),usable))
    pending=[]
    for j in range(3,8):
        low=projections+[t.attach(f,3,t.Part((),j)) for f in projections]
        assigned=False
        for z in range(6,14):
            pool=[]
            for aux in (None,4,5,*range(6,z)):
                if aux is None:
                    digits=[0]
                else:
                    digits=range(3,8) if aux<6 else range(26)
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
                rows.extend(added)
                assigned=True
                break
        if assigned:
            continue
        pending.append(j)
    assert pending==[6,7]
    # Last two Q1 exits. On one plane cover four Q2 columns, on the other four Q3 rows.
    for j,other in zip(pending,(4,5)):
        free=[f for f in projections if occupied.isdisjoint(moduli(
              f[0]|{3:t.Part((),j),other:t.Part((),3)}))]
        assert len(free)>=4
        rows.extend(r|{3:t.Part((),j)} for r in t.arrow(other,(),range(3,7),free[:4]))
    cells=[(pending[0],7,k) for k in range(3,8)]+[(pending[1],k,7) for k in range(3,8)]
    for digits,f in zip(cells,projections):
        rows.extend(r|{q:t.Part((),d) for q,d in zip(t.Q,digits)} for r in f)
    return rows


@cache
def keys_of(box):
    return tuple(tuple((p,d) for (p,_,_),d in zip(box,ds))
                 for ds in product(*(range(a,b+1) for _,a,b in box)))


def moduli(row):
    return keys_of(tuple((p,*t.limits(p,row[p],cutoff)) for p in sorted(row)))


def trim(row):
    rest = dict(row)
    kept = []
    for p,v in row.items():
        if v.exit is None:
            continue
        if len(v.word)+1<cutoff(p,v.word):
            kept.append(rest|{p:t.Part(v.word+(3**t.DEG[p]-1,),v.exit)})
        rest[p]=t.Part(v.word+(v.exit,))
    return kept


def parent(i,digit):
    u,a,v,b,w=t.PAIR[i]
    r={u:t.Part((a,)),v:t.Part((b,)),t.Q[i]:t.Part((digit,))}
    if digit==1:
        r[w]=t.Part((1-t.H[w],))
    return r


def grow(pool,p,ancestors,children):
    direct=[t.attach(f,p,node) for node in ancestors for f in pool]
    width=len(children)
    if width:
        direct.extend([r for node,f in zip(children,pool[start:]) for r in t.attach(f,p,node)]
                      for start in range(0,len(pool)-width+1,width))
    return direct


def outer_block(i,child,exit_digit):
    u,a,v,b,w=t.PAIR[i]
    q=t.Q[i]
    free_q=[p for p in t.Q if p!=q]
    word=(a,child)
    pool=[[{}]]
    pool=grow(pool,v,[t.ROOT,t.Part((b,)),t.Part((b,),exit_digit)],[])
    pool=grow(pool,u,[t.ROOT,t.Part((a,)),t.Part(word)],[t.Part(word+(k,)) for k in range(3)])
    pool=grow(pool,q,[t.ROOT,t.Part((1,))],[t.Part((1,k)) for k in range(9)])
    h=1-t.H[w]
    pool=grow(pool,w,[t.ROOT,t.Part((h,))],[t.Part((h,),d) for d in (0,1)])
    sizes=[len(pool)]
    for p in [*range(6,12),*free_q,12,13]:
        pool=grow(pool,p,[t.ROOT],[t.Part((),d) for d in range(3**DEG[p]-1)])
        sizes.append(len(pool))
    assert sizes==[52,54,56,58,60,62,64,72,81,84,87]
    z=14+6*i+2*child+exit_digit
    assert len(pool)>=81
    return [r|{z:t.Part((j,))} for j,f in enumerate(sorted(pool,key=len)[:81]) for r in f]


def words(p,part):
    if part.exit is None:
        return (part.word,)
    return tuple(part.word+(3**DEG[p]-1,)*k+(part.exit,)
                 for k in range(cutoff(p,part.word)-len(part.word)))


def verify_block(rows,i,child,exit_digit):
    """On each of 81 outer digits, intersect actual local trie masks on the target."""
    u,a,v,b,w=t.PAIR[i]
    target=parent(i,1)|{u:t.Part((a,child)),v:t.Part((b,),exit_digit)}
    guards={p:(3**DEG[p]-1,)*2 for p in range(3,14)}
    h=target[w].word
    guards[w]=h+(2,)*(cutoff(w,h)-1)
    z=max(rows[0])
    for digit in range(81):
        family=[r for r in rows if r[z].word==(digit,)]
        n=len(family)
        live={(1<<n)-1}
        for p in sorted(set().union(*family)-{z}):
            flags={}
            children={}
            def insert(word,flag):
                flags[word]=flags.get(word,0)|flag
                for k,x in enumerate(word):
                    children.setdefault(word[:k],set()).add(x)
            for k,r in enumerate(family):
                for word in words(p,r.get(p,t.ROOT)):
                    insert(word,1<<k)
            for word in words(p,target.get(p,t.ROOT)):
                insert(word,1<<n)
            if p in guards:
                insert(guards[p],1<<(n+1))
            stack=[((),0)]
            masks=set()
            while stack:
                word,mask=stack.pop()
                mask|=flags.get(word,0)
                branches=children.get(word,())
                if len(branches)<3**DEG[p] and mask>>n==1:
                    masks.add(mask&((1<<n)-1))
                stack.extend((word+(k,),mask) for k in branches)
            assert masks
            live={a&b for a in live for b in masks}
        assert 0 not in live


def verify(relaxed=None):
    core=[]
    for r in base(relaxed):
        degree=sum(DEG[p]*t.limits(p,v,cutoff)[0] for p,v in r.items())
        if degree==3 and any(p in t.Q and (v.exit==1 or p==relaxed and v.exit==0) for p,v in r.items()):
            core.extend(trim(r))
        else:
            core.append(r)
    proxies=[parent(i,1) for i in range(3)]
    if relaxed is not None:
        proxies.append(parent(t.Q.index(relaxed),0))
    assert t.check_finite_union(core+proxies,cutoff=cutoff)==87
    total,minimum,maximum=t.inspect(core,cutoff=cutoff)
    counts=Counter()
    for r in core:
        if sum(DEG[p]*t.limits(p,v,cutoff)[0] for p,v in r.items())==3:
            counts['quadratic' if any(p in t.Q for p in r) else 'linear']+=1
    assert counts=={'linear':7,'quadratic':3-int(relaxed is not None)}
    point=[(0,)*10]*14+[(j,) for j in (9,2,6,2,6,2,*([1]*12))]
    def hits_point(r):
        return all(any(point[p][:len(word)]==word for word in words(p,v)) for p,v in r.items())
    if relaxed==3:
        assert not any(map(hits_point,core))
    for i,child,j in product(range(3),range(3),range(2)):
        rows=outer_block(i,child,j)
        n,lo,hi=t.inspect(rows,DEG,cutoff)
        assert lo>=4 and len({max(r) for r in rows})==1
        if relaxed is None:
            verify_block(rows,i,child,j)
        elif relaxed==3:
            assert not any(map(hits_point,rows))
        total+=n
        maximum=max(maximum,hi)
    assert (total,minimum,maximum)==((372206 if relaxed is None else 387517),3,35)
    print("relaxed",relaxed,"minimum-degree classes",dict(counts),
          "finite classes",total,"degree range",(minimum,maximum))


def low_spectrum_gap():
    degrees=(1,1,1,2,2,2)
    def keep(e):
        return 1-F(1,3**(e*(3//e))*(3**e-1))
    @cache
    def weight(ds):
        small=sum(F(1,3**k) for exps in product(*(range(1,3//e+1) for e in ds))
                  if (k:=sum(e*d for e,d in zip(ds,exps)))<4)
        return (prod(F(1,3**e-1) for e in ds)-small)/prod(map(keep,ds))
    @cache
    def survival(ds):
        if not ds:
            return F(1)
        value=survival(ds[1:])
        for size in range(1,len(ds)):
            for ids in combinations(range(1,len(ds)),size):
                group=tuple(ds[i] for i in (0,*ids))
                rest=tuple(ds[i] for i in range(1,len(ds)) if i not in ids)
                value-=weight(group)*survival(rest)
        assert value>0
        return value
    for n in range(7):
        for ds in combinations(degrees,n):
            survival(ds)
    gap=prod(map(keep,degrees))*survival(degrees)
    assert gap==F(1568639953,58773123072)
    assert prod(F(3**e,3**e-1) for e in degrees)/(3**5-1)<gap


if __name__=="__main__":
    # Conditional union bound on XY for an outer quadratic, using just one other quadratic.
    assert (F(5,2)**2*F(3,2)*F(9,8)/8-F(10,3)/9)==F(13105,13824)<1
    verify()
    verify(3)
    low_spectrum_gap()

