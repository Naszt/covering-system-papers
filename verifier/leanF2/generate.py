"""Compile the paper's example to an untrusted digit-decision certificate.
Run from this directory with python -B generate.py. Lean verifies the output.
"""
from pathlib import Path
import argparse
import json
import sys
from itertools import product

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checks"))
import verify_f2_degree_eight as v

deg = [1, 1, 2, 3, 3] + [4]*3 + [5]*6 + [6]*9 + [7]*18 + [8]*30 + [9]*56
cut = [8, 8, 4, 3, 3] + [0]*122
plans, rows, nodes = {}, {}, {}
labels = {0:22,1:23,2:41,3:71}


def terminal(p, words):
    # No interior label may have degree nine. S9 can use S1,...,S8.
    limit = 14 if p < 22 else {6: 22, 7: 23, 8: 41, 9: 71}[deg[p]]
    d = list(map(len,words))
    for low in [range(len(d)),sorted(range(len(d)),key=lambda i:(d[i]==0,deg[i],i)),[1,0,2,4,3]]:
        for high in [list(range(5,limit)), [*range(8,14),*range(5,8),*range(14,limit)]]:
            if p < 22:
                order = [0,1,2,*range(8,13),3,5,6,7,4,13]
            else:
                order = [*low,*high]
            n, bad = 1, {0}
            cell = []
            for i in order:
                w = words[i] if i<len(words) else ()
                cell.append((i,w))
                if deg[i]==1:
                    bad.add(n)
                n = (len(w)+1)*n + n//(2**deg[i]-1)
            if deg[p]==6:
                slots = [j+(6 if p==22 else 2 if j<2 else 3) for j in range(63)]
                if max(slots)>=n or bad.intersection(slots):
                    continue
            elif n < 2**deg[p]-1+(deg[p]==7):
                continue
            plans[p] = cell[::-1]
            return ('P',p)
    raise ValueError((p,d,n,bad))


def node(*key):
    return nodes.setdefault(key,len(nodes))


def branch(i,k,kids):
    kids = tuple(kids)
    assert len(kids)==2**deg[i]-(k==cut[i])
    return node(2+i,k,*kids)


def leaf(r):
    row = tuple(sorted((i,w) for i,w in r.items() if w))
    assert sum(deg[i]*len(w) for i,w in row)>=8
    return node(0,rows.setdefault(row,len(rows)))


def resolve(ctx, pattern):
    # A marker -1 is a binary ray. All its exits have the same child.
    for i,w in pattern.items():
        if w and w[-1]==-1:
            k = len(w)-1
            while k<len(ctx.get(i,())) and ctx[i][k]==1:
                k+=1
            if k>=len(ctx.get(i,())):
                return branch(i,k,(resolve(ctx|{i:ctx.get(i,())+(b,)},pattern)
                                   for b in range(2-(k==cut[i]))))
            pattern = pattern|{i:ctx[i][:k+1]}
    return leaf(pattern)


# An input is a pair of a partial row and an optional tree of further exits.
def emit(ctx, item, base=None):
    fixed,tree = item
    row = (base or {})|fixed
    if tree is None:
        return resolve(ctx,row)
    i,d,children = tree
    q = 2**deg[i]
    def select(k):
        def go(b):
            if b==q-1:
                return select(k+1)
            return emit(ctx,children[b],row|{i:row.get(i,())+(q-1,)*(k-d)+(b,)})
        return branch(i,k,(go(b) for b in range(q-(k==cut[i]))))
    return select(d)


def primary(p, ctx):
    def length(it):
        _, t=it
        if t is None:
            return 1
        i,k,gs=t
        return (cut[i]-k+1)*sum(map(length,gs))

    bank = [(0,({},None))]
    for i in range(5 if p<8 else 8):
        w = ctx.get(i,())
        single = p>=8 and i==2
        width = 2**deg[i]-1
        new = []
        for j in range((0 if single else len(w))+1):
            for a,(r,t) in bank:
                new.append((a+j*deg[i],(r|{i:w[:j]},t)))
        if single:
            new.extend((a+deg[i],(r|{i:w},t)) for a,(r,t) in bank)
        else:
            for j in range(0,len(bank)-width+1,width):
                group = [r for a,r in bank[j:j+width]]
                new.append((min(a for a,_ in bank[j:j+width])+(len(w)+1)*deg[i],
                            ({i:w},(i,len(w),group))))
        # In the quintic bank put small subtrees first once X,Y are fixed.
        # This limits duplication when the two extra R arrows are expanded.
        if p < 8 or i < 2:
            bank = sorted(new, key=lambda r: -r[0])
        else:
            bank = sorted(new, key=lambda r: length(r[1]))
    raw = [r for a,r in bank if a+deg[p]>=8]
    if p>=8:
        first = [r for a,r in bank[:31]]
        raw = raw[:29]+[({},(8+(p-8+k)%6,0,first)) for k in [1,2]]
    assert len(raw)>=2**deg[p]-1,(p,len(raw))
    return emit(ctx,({},(p,0,raw[:2**deg[p]-1])))


def shape(words,s):
    return {i:(w[:k] if k>=0 else w+(-1,)) for i,(w,k) in enumerate(zip(words,s))}


def old_rows(old):
    for row in old:
        ranges=[]
        for i,p in enumerate(v.AX):
            a=row.get(p,v.seven.ROOT)
            if a.exit is None:
                ranges.append([a.word])
            else:
                ranges.append([a.word+(2**deg[i]-1,)*n+(a.exit,) for n in range(cut[i]-len(a.word)+1)])
        for w in product(*ranges):
            if sum(len(t)*deg[i] for i,t in enumerate(w))>=8:
                r = {i:t for i,t in enumerate(w) if t}
                yield r,('L',r)


def solve(ctx, options):
    live = []
    for goal,out in options:
        missing = []
        for i,w in goal.items():
            c = ctx.get(i,())
            n = min(len(c),len(w))
            if c[:n]!=w[:n]:
                break
            if len(w)>n:
                missing.append(i)
        else:
            if not missing:
                if out[0]=='P':
                    return node(1,out[1])
                if out[0]=='L':
                    return resolve(ctx,out[1])
                return emit(ctx,out[1])
            live.append((goal,out,missing))
    assert live,ctx
    i = min(live,key=lambda z:len(z[2]))[2][0]
    k = len(ctx.get(i,()))
    return branch(i,k,(solve(ctx|{i:ctx.get(i,())+(j,)},[(g,o) for g,o,_ in live])
                       for j in range(2**deg[i]-(k==cut[i]))))


def make(write):
    data=json.loads(v.CERTIFICATE.read_text())
    old,_=v.low_stage(data["plane"],data["sextic_target"])
    opts=list(old_rows(old))
    for op,_,w,z in data['actions']:
        w=list(map(tuple,w))
        if op=='p':
            out=terminal(labels[z],w)
            labels[z]+=1
        elif op=='h':
            p=4+int(z[0][1:])
            out=('H',({},(p,0,[(shape(w,s),None) for s in z[1]])))
        else:
            out=('L',shape(w,z))
        opts.append(({i:t for i,t in enumerate(w) if t},out))

    def start(x,y):
        ctx={0:x,1:y}
        if (x,y) in [((0,1),(1,)),((1,0),(0,))]:
            def zsplit(k):
                return branch(2,k,(primary((8 if x==(0,1) else 11)+j,ctx|{2:(3,)*k+(j,)})
                                   if j<3 else zsplit(k+1) for j in range(4-(k==cut[2]))))
            return zsplit(0)
        if x==(1,0):
            return branch(1,1,(primary(5+j,ctx|{1:y+(j,)}) for j in range(2)))
        if x==(1,1):
            def yy(t):
                if t==(0,0):
                    return primary(7,{0:x,1:t})
                if t==(1,1):
                    return solve({0:x,1:t},opts)
                return branch(2,0,(node(1,terminal(14+4*t[0]+k,[x,t,(k,)])[1]) for k in range(4)))
            return branch(1,1,(yy(y+(j,)) for j in range(2)))
        return solve(ctx,opts)

    root=branch(0,0,(branch(0,1,(branch(1,0,(start((a,b),(c,)) for c in range(2)))
                              for b in range(2))) for a in range(2)))
    keys={tuple((i,len(w)) for i,w in r) for r in rows}
    assert len(rows)==len(keys),(len(rows),len(keys))
    assert set(plans)==set(range(14,127))-{40}
    print(len(rows),len(nodes),root)
    def cell(c):
        return ' '.join(str(i)+''.join(':'+str(b) for b in w) for i,w in c)
    def check(name, lines):
        path = Path(__file__).with_name(name)
        content = '\n'.join(lines).encode('ascii')
        if write:
            path.write_bytes(content)
        elif path.read_text(encoding='ascii').encode('ascii') != content:
            raise ValueError(f"certificate mismatch in {name}")
    check('plans.dat', (cell(plans.get(i, [])) for i in range(127)))
    check('rows.dat', (cell(c) for c in rows))
    check('tree.dat', (' '.join(map(str, r)) for r in nodes))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='replace the three certificate files')
    make(parser.parse_args().write)
