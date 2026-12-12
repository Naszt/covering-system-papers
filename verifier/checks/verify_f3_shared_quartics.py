"""Degree-three exceptions over F_3[x]: reuse quartic digits across cylinders."""
from functools import cache
from collections import Counter
import verify_f3_quartic_replacements as old
from verify_f3_degree_three import Part, ROOT, Q

DEG = old.DEG


def core():
    relaxed=3
    result=[]
    for row in old.base(relaxed):
        low=sum(DEG[p]*old.t.limits(p,v,old.cutoff)[0] for p,v in row.items())
        if low==3 and any(p in Q and (v.exit==1 or p==relaxed and v.exit==0)
                          for p,v in row.items()):
            result.extend(old.trim(row))
        else:
            if max(row)==3 and row[3].exit==6 and 2 in row:
                row=row|{2:Part((),1-row[2].exit)}
            if max(row)==5 and row[5].exit==6 and 0 in row and 4 not in row and 3 not in row:
                row=row|{0:Part((),1-row[0].exit)}
            if max(row)==5 and 3 in row and row[5].exit==2 and row[3].exit==0 and len(row)==3:
                row={3:row[3],5:row[5]}
            if set(row)=={3,5} and row[3].exit==7:
                row=row|{2:Part((2,))}
            result.append(row)
    return result


def panels():
    for i in range(3):
        yield old.parent(i,1)
    for j in range(3):
        yield old.parent(0,0)|{2:Part((j,))}


def split(panel,p):
    for j in range(3):
        yield panel|{p:Part(panel[p].word+(j,))}


def matches(node,part,p):
    if node.word[:len(part.word)]!=part.word:
        return False
    if part.exit is None:
        return True
    return next((j for j in node.word[len(part.word):] if j!=3**DEG[p]-1),None)==part.exit


def missing(rows,target,p):
    hit={r[p].exit for r in rows if p in r and not r[p].word and r[p].exit is not None
         and all(j==p or matches(target.get(j,ROOT),v,j) for j,v in r.items())}
    return tuple(j for j in range(3**DEG[p]-1) if j not in hit)


@cache
def order(steps):
    if not steps:
        return 1,()
    options=[]
    for i,(a,b) in enumerate(steps):
        if i and steps[i-1]==steps[i]:
            continue
        n,prev=order(steps[:i]+steps[i+1:])
        options.append((n*a+n//b,prev+((a,b),)))
    return max(options)


def build_bank(rows,target):
    digits={p:missing(rows,target,p) if p not in target else tuple(range(3**DEG[p]-1))
            for p in range(14)}
    digits={p:tuple(sorted(ds,key=lambda k:k!=1)) if p==4 and p not in target else ds for p,ds in digits.items()}
    params={p:(1+len(target.get(p,ROOT).word),len(digits[p])) for p in range(14)}
    n,seq=order(tuple(sorted(params.values())))
    pool=[[{}]]
    for step in seq:
        p=next(p for p,v in params.items() if v==step)
        del params[p]
        w=target.get(p,ROOT).word
        if p==4 and p not in target and len(pool)>=2*len(digits[p]):
            for j,k in enumerate((2,1,0),1):
                if len(pool)<(j+1)*len(digits[p]):
                    break
                slot=j*len(digits[p])
                if [{k:Part(target[k].word[:1])}] in pool:
                    pos=pool.index([{k:Part(target[k].word[:1])}])
                    pool[pos],pool[slot]=pool[slot],pool[pos]
        pool=old.grow(pool,p,[Part(w[:j]) for j in range(len(w)+1)],
                      [Part(w,j) for j in digits[p]])
    assert len(pool)==n
    return pool


def spill(pool,target):
    return {j for j,f in enumerate(pool[:81]) if any(
        all(matches(target.get(k,ROOT),v,k) for k,v in r.items()) for r in f)}


AXES=(2,1,1,2,2,1)
HELPERS=(
    (5,3), (10,11,14,17,6,12), (11,10,1,16,12,7),
    (9,1,12,2), (3,7,9,10,0,14), (4,8,3,9,15,11),
    (8,13,12,14,2,11,0), (6,13,14,12,10,11,16), (7,13,14,12,11,2,3),
    (), (0,5,6,11,14), (16,4,0,14,13),
    (), (0,12,10), (16,0,9,15,12),
    (7,16,17), (9,10,0,5,4), (10,7,2,8,0),
)


def cap(p,word):
    assert p<14
    if p>=3:
        # A trimmed old arrow at (8,) still belongs to the root ray.
        ray=old.t.strip_ray(word,3**DEG[p]-1)
        return 2 if not ray else 3+ray[0]
    ray=old.t.strip_ray(word,2)
    if len(ray)==2 and ray!=(2,old.t.H[p]):
        return 10+3*ray[0]+ray[1]
    return old.cutoff(p,word)


def guards(targets):
    extra=set()
    for target in targets:
        for p,part in target.items():
            w=part.word
            if cap(p,w)<= (2 if p>=3 else 9):
                continue
            extra.add((p,w+(3**DEG[p]-1,)*(cap(p,w)-len(w))))
    return [{p:Part(w)} for p,w in sorted(extra)]


def audit_inputs(target,pool,digits):
    for family in pool:
        # Reverse the grouping construction by peeling its last common
        # exit. This tests all children of the selected axis, even if the
        # subordinate families use different axes.
        def covers(rows):
            uncovered=[]
            for row in rows:
                tests={}
                for p,v in row.items():
                    w=target.get(p,ROOT).word
                    if v.exit is None:
                        assert w[:len(v.word)]==v.word
                    else:
                        assert v.word==w and v.exit in digits[p]
                        tests[p]=v.exit
                uncovered.append(tests)
            def check(cells):
                if any(not cell for cell in cells):
                    return True
                if not cells:
                    return False
                common=set.intersection(*(set(c) for c in cells))
                if not common:
                    return False
                p=min(common)
                groups={d:[] for d in digits[p]}
                for cell in cells:
                    groups[cell[p]].append({j:k for j,k in cell.items() if j!=p})
                return all(check(g) for g in groups.values())
            return check(uncovered)
        assert covers(family)


def statistics(pool,target):
    # The exponent of each axis is either a fixed ancestor depth or in
    # the unique deeper interval. Thus lower endpoints distinguish boxes.
    seen=set()
    stats=[]
    for family in pool:
        count=top=0
        for row in family:
            key=degree=0
            size=1
            for p,v in row.items():
                a,b=old.t.limits(p,v,cap)
                assert 0<a<=b and a<=3
                assert all(0<=d<3**DEG[p] for d in v.word)
                depth=len(target.get(p,ROOT).word)
                if v.exit is None:
                    assert a<=depth
                else:
                    assert 0<=v.exit<3**DEG[p]-1 and a==depth+1
                key+=a<<(2*p)
                size*=b-a+1
                degree+=DEG[p]*b
            assert key not in seen
            seen.add(key)
            count+=size
            top=max(top,degree)
        stats.append((count,top))
    return stats


def grouped(stats):
    return sum(n for n,_ in stats),4+max(top for _,top in stats)


def check_deletions(rows, tails, pools):
    # All unlisted digits are zero. The first digit 1 on every quartic
    # selects an initial input, so no row from any helper edge can fire.
    witnesses = (
        ("20", "00", "20", "333"), ("00", "20", "20", "333"),
        ("10", "00", "20", "776"), ("21", "10", "00", "333"),
        ("00", "21", "10", "333"), ("00", "10", "21", "333"),
        ("00", "10", "00", "333"), ("10", "00", "00", "303"),
        ("20", "10", "10", "330"),
    )
    seen = set()
    for a, b, c, q in witnesses:
        words = [tuple(map(int, w)) for w in (a, b, c, *q)] + [(25,)]*8

        def hit(row):
            return all(any((words[p]+(0,)*20)[:len(w)] == w for w in options(p, v))
                       for p, v in row.items())

        def options(p, v):
            if v.exit is None:
                return (v.word,)
            return [v.word+(3**DEG[p]-1,)*k+(v.exit,)
                    for k in range(cap(p, v.word)-len(v.word))]

        assert not any(hit(row) for pool in pools for row in pool[1])
        only, = [r for r in rows+tails if hit(r)]
        assert not any(map(hit, old.trim(only)))
        modulus = tuple(sorted((p, len(v.word)+int(v.exit is not None))
                               for p, v in only.items()))
        assert sum(DEG[p]*d for p, d in modulus) == 3
        seen.add(modulus)
    assert len(seen) == 9


def complete_column(i, target, pools, edges):
    pool = pools[i][:81]
    stats = statistics(pool, target)
    for j in HELPERS[i]:
        assert i != j and (j, i) not in edges and (i, j) not in edges
        edges.add((i, j))
        active = sorted(set(range(81)) - spill(pools[j], target))
        assert 0 < len(active) <= len(stats) < 81
        chosen = sorted(range(len(stats)), key=stats.__getitem__)[:len(active)]
        family = [r | {14+j: Part((d,))} for d, k in zip(active, chosen) for r in pool[k]]
        assert all(14+j not in r for k in chosen for r in pool[k])
        pool.append(family)
        stats.append(grouped([stats[k] for k in chosen]))
    assert len(pool) == 81
    column = [r | {14+i: Part((d,))} for d, f in enumerate(pool) for r in f]
    return column, grouped(stats)


def iter_classes():
    """Stream actual CRT prefix dictionaries. Unlisted axes are unrestricted."""
    rows = core()
    targets = [s for block, p in zip(panels(), AXES) for s in split(block, p)]

    def expand(row):
        choices = []
        for p, v in row.items():
            if v.exit is None:
                choices.append((v.word,))
            else:
                choices.append(tuple(v.word + (3**DEG[p]-1,)*k + (v.exit,)
                                     for k in range(cap(p, v.word)-len(v.word))))
        for words in old.product(*choices):
            yield dict(zip(row, words))

    for row in rows + guards(targets):
        yield from expand(row)
    pools = [build_bank(rows, s) for s in targets]
    edges = set()
    for i, target in enumerate(targets):
        column, _ = complete_column(i, target, pools, edges)
        for row in column:
            yield from expand(row)


def verify():
    rows=core()
    blocks=list(panels())
    assert old.t.check_finite_union(rows+blocks,cutoff=old.cutoff)==87
    targets=[s for block,p in zip(blocks,AXES) for s in split(block,p)]
    assert len(targets)==len(HELPERS)==18
    tails=guards(targets)
    assert all(old.t.limits(p,v,cap)==old.t.limits(p,v,old.cutoff)
               for r in rows for p,v in r.items())
    total,lo,hi=old.t.inspect(rows+tails,cutoff=old.cutoff)
    counts=Counter(max(r)>=3 for r in rows
                   if sum(DEG[p]*old.t.limits(p,v,old.cutoff)[0] for p,v in r.items())==3)
    assert lo==3 and counts=={False:7,True:2}
    pools=[build_bank(rows,s) for s in targets]
    check_deletions(rows, tails, pools)
    print("bank lengths",list(map(len,pools)),"extra pure guards",len(tails))
    edges=set()
    for i,target in enumerate(targets):
        pool=pools[i][:81]
        assert pool[0]==[{}]
        digits={p:missing(rows,target,p) if p not in target else range(3**DEG[p]-1)
                for p in range(14)}
        audit_inputs(target,pool,digits)
        column,(n,top)=complete_column(i,target,pools,edges)
        # Recount the assembled rows independently of the grouping recurrence.
        assert {r[14+i].word for r in column} == {(d,) for d in range(81)}
        assert all(len(r[14+i].word)==1 and r[14+i].exit is None for r in column)
        assert sum(old.t.size(r,cap) for r in column)==n
        assert max(sum(DEG[p]*old.t.limits(p,v,cap)[1] for p,v in r.items())
                   for r in column)==top
        total+=n
        hi=max(hi,top)
    assert (len(edges),total,hi)==(82,76590731,71)
    print("edges",len(edges),"classes",total,"degree range",lo,hi,"exceptions",counts)


if __name__=='__main__':
    verify()


