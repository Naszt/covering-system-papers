"""Quartic support matching for ternary polynomial covers.

The caller supplies the certified lower family and panels in verifier/checks
notation.  Every panel fixes three linear heads and one quadratic head.
The caller verifies its own lower cover after adding m.guards(targets).
"""
from collections import Counter
from functools import cache
from itertools import product


import verify_f3_shared_quartics as m
from verify_f3_shared_quartics import old, Part, ROOT, DEG, Q
import verify_f3_eight_cubics as e

t = old.t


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


def slots(n,widths,cap):
    """A slot (i,t) at column size t chooses one unused unordered edge."""
    owners={}
    locked=set()
    def place(i,t,seen):
        for j in sorted(range(len(n)), key=lambda j:(widths[i][j],-n[j])):
            if i==j or widths[i][j]>t:
                continue
            edge=tuple(sorted((i,j)))
            if edge in seen or edge in locked:
                continue
            seen.add(edge)
            if edge not in owners or place(*owners[edge],seen):
                owners[edge]=(i,t)
                return True
        return False
    holes=[]
    for t0 in range(min(n),cap):
        for i in range(len(n)):
            if n[i]<=t0 and not place(i,t0,set()):
                holes.append((i,t0))
    # Pay any remaining slots by two strips followed by their residual cells.
    pairs={}
    unpaid=[]
    for i,t0 in holes:
        choices=[]
        for j in range(len(n)):
            for k in range(j):
                if i in (j,k) or min(widths[i][j],widths[i][k])<=t0:
                    continue
                if (widths[i][j]-t0)*(widths[i][k]-t0)>t0:
                    continue
                edges={tuple(sorted((i,u))) for u in (j,k)}
                if not edges & locked:
                    choices.append((len(edges & owners.keys()),j,k,edges))
        for _,j,k,edges in sorted(choices):
            prev=owners.copy()
            locked.update(edges)
            lost=[owners.pop(edge) for edge in edges if edge in owners]
            if all(place(ii,tt,set()) for ii,tt in lost):
                pairs[i,t0]=(j,k)
                break
            locked.difference_update(edges)
            owners=prev
        else:
            unpaid.append((i,t0))
    pairs.update({slot:sum(edge)-slot[0] for edge,slot in owners.items()})
    invites=[tuple(pairs[i,k] for k in range(n[i],cap) if (i,k) in pairs)
             for i in range(len(n))]
    return unpaid,invites


class Panels:
    def __init__(self,rows,cap=81):
        assert cap in (80,81)
        self.cap=cap
        self.buckets={p:[[] for _ in range(3**DEG[p]-1)] for p in range(3,14)}
        for r in rows:
            for p,v in r.items():
                if p>=3 and not v.word and v.exit is not None and all(k==p or k<6 for k in r):
                    self.buckets[p][v.exit].append({k:w for k,w in r.items() if k!=p})
        # A root tail on a free quadratic or cubic must be covered in advance.
        assert all({p:Part((3**DEG[p]-1,)*2)} in rows for p in range(3,14))

    def digits(self,x):
        return {p:tuple(range(3**DEG[p]-1)) if p in x else
                tuple(j for j,f in enumerate(self.buckets[p]) if not covers(f,x))
                for p in range(14)}

    def grow(self,pool,x,g,coords):
        for p in coords:
            node=x.get(p,ROOT)
            assert node.exit is None and g[p]
            w=node.word
            pool=old.grow(pool,p,[Part(w[:j]) for j in range(len(w)+1)],
                          [Part(w,j) for j in g[p]])
        return pool

    def complete(self,pool,x,g,coords):
        params={p:(1+len(x.get(p,ROOT).word),len(g[p])) for p in coords}
        @cache
        def best(steps):
            if not steps:
                return len(pool),()
            return max((a*n+n//b,seq+((a,b),))
                for i,(a,b) in enumerate(steps) if not i or steps[i-1]!=steps[i]
                for n,seq in [best(steps[:i]+steps[i+1:])])
        n,seq=best(tuple(sorted(params.values())))
        order=[]
        for step in seq:
            p=next(p for p in params if params[p]==step)
            del params[p]
            order.append(p)
        result=self.grow(pool,x,g,order)
        assert len(result)==n
        return result

    def initial(self,x,g,style):
        if style=='common':
            assert 3 in x and len(x[2].word)==2
            base=t.low_bank([x[0],x[1],ROOT])[:6]
            base=base+[t.attach(f,3,x[3]) for f in base]
            cols=[(p,g[p]) for p in (4,5)]
            if (len(g[4]),len(g[5]))==(8,7):
                pool=e.crossing(base,cols)
            else:
                pool=self.grow(base,x,g,(4,5))
            pool=self.grow(pool,x,g,[2])
            return self.complete(pool,x,g,range(6,14))
        if style=='binary':
            base=t.low_bank([x[p] for p in range(3)])
            assert len(base)==18
            pool=self.grow(base,x,g,(3,4,5))
            return self.complete(pool,x,g,range(6,14))
        assert style=='ordinary'
        return self.complete([[{}]],x,g,range(14))

    def prepare(self,targets,styles):
        self.targets=targets
        self.styles=styles
        self.active=[self.digits(x) for x in targets]
        self.pools=[self.initial(x,g,style)[:self.cap]
                    for x,g,style in zip(targets,self.active,styles,strict=True)]
        self.n=list(map(len,self.pools))
        print('lengths',self.n,flush=True)
        self.widths=[]
        for i,(x,g) in enumerate(zip(targets,self.active,strict=True)):
            columns=[]
            for j,pool in enumerate(self.pools):
                if i==j:
                    assert all(covers(f,x,g) for f in pool)
                    columns.append(0)
                else:
                    columns.append(self.cap-sum(covers(f,x,g) for f in pool))
            self.widths.append(columns)
        self.holes,self.invites=slots(self.n,self.widths,self.cap)
        return self.holes

    def stats(self,i):
        seen=set()
        x=self.targets[i]
        out=[]
        for family in self.pools[i]:
            size=top=0
            for row in family:
                sig=[]
                n=1
                degree=0
                for p,v in sorted(row.items()):
                    a,b=t.limits(p,v,m.cap)
                    node=x.get(p,ROOT)
                    h=len(node.word)
                    assert 0<a<=b
                    assert all(0<=d<3**DEG[p] for d in v.word)
                    if v.exit is not None:
                        assert 0<=v.exit<3**DEG[p]-1 and v.word==node.word and a==h+1
                    else:
                        assert a<=h
                    sig.append((p,a))
                    degree+=b*DEG[p]
                    n*=b-a+1
                assert tuple(sig) not in seen
                seen.add(tuple(sig))
                size+=n
                top=max(top,degree)
            out.append((size,top))
        return out

    def combined(self):
        if self.holes:
            raise ValueError(('unpaid quartic slots',self.holes))
        seen=set()
        self.bindings=[]
        result=[]
        depth=1 if self.cap==81 else 244
        for i,(x,g,helpers) in enumerate(zip(self.targets,self.active,self.invites,strict=True)):
            stats=self.stats(i)
            assigned=[]
            for step in helpers:
                group=(step,) if isinstance(step,int) else step
                rest=[]
                links=[]
                chosen=sorted(range(len(stats)),key=stats.__getitem__)
                for j in group:
                    edge=tuple(sorted((i,j)))
                    assert i!=j and edge not in seen
                    seen.add(edge)
                    active=sorted(set(range(self.cap))-
                        {d for d,f in enumerate(self.pools[j]) if covers(f,x,g)})
                    assert len(stats)<self.cap
                    if len(group)==1:
                        assert 0<len(active)<=len(stats)
                    else:
                        assert len(active)>len(stats)
                        rest.append(active[len(stats):])
                    links.extend((((j,d),),k) for d,k in zip(active,chosen))
                if len(group)==2:
                    terms=list(product(*rest))
                    assert len(terms)<=len(stats)
                    links.extend((tuple(zip(group,ds)),k) for ds,k in zip(terms,chosen))
                assigned.append(tuple(links))
                stats.append((sum(depth**len(labels)*stats[k][0] for labels,k in links),
                              max(4*depth*len(labels)+stats[k][1] for labels,k in links)))
            assert len(stats)==self.cap
            self.bindings.append(assigned)
            count=depth*sum(n for n,_ in stats)
            maximum=4*depth+max(h for _,h in stats)
            if self.cap==80:
                # One fresh quintic axis supplies the terminal digits.
                count+=243
                maximum=max(maximum,4*244+5)
            result.append((count,maximum))
        return result

    def iter_column(self,i):
        """Recursively stream symbolic rows, with U numbered 32 for cap=80."""
        def tag(p,d):
            return Part((d,)) if self.cap==81 else Part((),d)
        def inputs(k):
            if k<self.n[i]:
                yield from self.pools[i][k]
                return
            links=self.bindings[i][k-self.n[i]]
            for labels,child in links:
                for r in inputs(child):
                    assert all(14+j not in r for j,d in labels)
                    yield r | {14+j:tag(14+j,d) for j,d in labels}
        for k in range(self.cap):
            for r in inputs(k):
                assert 14+i not in r
                yield r | {14+i:tag(14+i,k)}
        if self.cap==80:
            for d in range(243):
                yield {14+i:Part((80,)*(2+d)),32:Part((d,))}


def solve(rows,panels=None,axes=None,cap=81,short=False):
    panels=list(m.panels()) if panels is None else list(panels)
    axes=m.AXES if axes is None else axes
    targets=[]
    styles=[]
    for i,(x,p) in enumerate(zip(panels,axes,strict=True)):
        if short and i==3:
            targets.extend(x|{2:Part(x[2].word,d)} for d in (0,1))
            styles.extend(['binary']*2)
        else:
            targets.extend(m.split(x,2 if short and i==5 else p))
            styles.extend(['ordinary']*3)
    if short:
        for j in (11,12,15):
            styles[j]='common'
    assert len(targets)<=18
    q=Panels(rows,cap)
    q.prepare(targets,styles)
    if q.holes:
        print('holes',q.holes)
        for i,n in enumerate(q.n):
            print(i,n,q.widths[i])
    result=q.combined()
    return targets,q.invites,m.guards(targets),result


if __name__=='__main__':
    import verify_f3_seven_cubics as s
    rows,_=s.build()
    for cap,short in [(81,False),(80,True)]:
        targets,links,tails,res=solve(rows,cap=cap,short=short)
        n,lo,hi=t.inspect(rows+tails,cutoff=m.cap)
        print(links, n+sum(c for c,h in res),lo,max(hi,max(h for c,h in res)))

