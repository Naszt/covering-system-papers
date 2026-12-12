"""Cubic projections for F_3[x] from the two finite branches of a deep exit."""
from itertools import product
from verify_f3_seven_cubics import t, S, E, L, Q, SEVEN, ALL, Part, e


def _words(axis):
    h = t.H[axis]
    return ((2,h,0), (2,h,1), (2,h,2), (2,2,h))


def depth_overrides(axis):
    """Fresh guard depths. The ray 2,h,2 already ends at depth nine."""
    a,b,_,c = _words(axis)
    return {a:19, b:20, c:21}


def extra_guards(axis):
    return [{axis:Part(w+(2,)*(d-len(w)))} for w,d in depth_overrides(axis).items()]


def _expand(family,axis):
    # The pure row L_axis(222;h) covers any further exits.
    h=t.H[axis]
    return [r | {axis:Part(w)} if w else r for r in family
            for w in (((2,h),(2,2,h)) if r.get(axis)==E[axis] else ((),))]


def _bundles(axis,mid):
    """Return the regular inputs and the projections omitting the deep axis."""
    if mid is None:
        bank=e.deep((axis,))[:18]
        lower=[f for f in bank if all(axis not in r for r in f)]
        assert len(lower)==6
    else:
        assert 0<=axis<3 and 0<=mid<3 and mid!=axis
        p=3-axis-mid
        lower=[[{}], [{mid:L[mid]}], [{p:S[p]}], [{mid:L[mid],p:S[p]}],
               [{p:Part(S[p].word,0)}, {p:Part(S[p].word,1),mid:L[mid]}]]
        bank=lower+[[r|{axis:v} for r in f] for v in (Part((2,)),E[axis]) for f in lower]
    return [_expand(f,axis) for f in bank], lower


def _build(axis,mid,wide):
    bank,low=_bundles(axis,mid)
    n=len(bank)
    assert (n,len(low)) in ((15,5),(18,6))
    # Take one extra input on 5 or 6 of the 8 depth-four binary exits.
    exits=[Part(w,d) for w in _words(axis) for d in (0,1)]
    # Keep the shortest ray among the exits repeated in the bonus rows.
    exits.sort(key=lambda x: x.word[-1]==2)
    tail=exits[len(low):]
    extra=[r|{axis:v} for f,v in zip(low,exits) for r in f]
    # On each nonempty quadratic support the other exits have their own
    # copies of the low projections. Group them to make one or three
    # bonus inputs on the residual set.
    bonus=[[r|{axis:v} for f,v in zip(low[k:],tail) for r in f]
           for k in range(0,len(low)-len(tail)+1,len(tail))]
    assert len(bonus)==(1 if mid is not None else 3)
    p,q=[j for j in Q if j!=wide]
    take={}

    def tag(support,coords):
        out=[]
        used=take.get(support,0)
        for ds in coords:
            assert used<n+len(bonus)
            labels={j:Part((),d) for j,d in zip(support,ds,strict=True)}
            f=bank[used] if used<n else bonus[used-n]
            out.extend(r|labels for r in f)
            used+=1
        take[support]=used
        return out

    def strips(j,digits):
        return tag((j,),((d,) for d in digits))

    out=list(bank)
    for j,ds in ((p,SEVEN),(q,SEVEN),(wide,ALL)):
        for _ in range(n//len(ds)):
            out.append(strips(j,ds))

    if mid is not None:
        # Fill the sixth slot on the seven wide strips and the last plane.
        out.append(strips(wide,ALL[:7])+tag((p,wide),product(SEVEN,ALL[7:])))
        # The last slot leaves a grid 5 x 5 x 7 on the last three exits.
        extra+=strips(p,SEVEN[:2])+strips(q,SEVEN[:2])+strips(wide,ALL[:1])
        x,y,z=SEVEN[2:],SEVEN[2:],ALL[1:]
        extra+=tag((p,q), list(product(x[:3],y))+[(x[3],y[4])])
        extra+=tag((p,wide), list(product(x[4:],z))+list(product(x[3:4],z[:2])))
        extra+=tag((q,wide),product(y[:4],z[2:6]))
        extra+=tag((p,q,wide),product(x[3:4],y[:4],z[6:]))
    else:
        # The seventh slot leaves nine pairs in the two narrow axes.
        out.append(strips(p,SEVEN[:4])+strips(q,SEVEN[:4])+strips(wide,ALL[:2])
                   +tag((p,q),product(SEVEN[4:],SEVEN[4:])))
        # The eighth slot leaves a grid 4 x 4 x 5 on the last two exits.
        extra+=strips(p,SEVEN[:3])+strips(q,SEVEN[:3])+strips(wide,ALL[:3])
        extra+=tag((p,q),product(SEVEN[3:6],SEVEN[3:]))
        extra+=tag((p,wide),product(SEVEN[6:],ALL[3:]))
    assert len(out)+1==(22 if mid is not None else 26)
    return out+[extra]


def _face():
    """20 inputs on A20 B0 C0 using C-degree at most two."""
    a=[{}, {0:Part((2,))}, {0:Part((2,0))}]
    b=[{}, {1:S[1]}]
    c=[{}, {2:Part((0,))}]
    x,y=[{0:Part((2,0),d)} for d in (0,1)]
    u,v=[{1:Part((0,),d)} for d in (0,1)]
    ds=[{2:Part((0,d))} for d in range(3)]
    bank=[[r|s|t] for r,s,t in product(a,b,c)]
    bank.extend([x|r,y|r|c[1]]for r in b)
    bank.extend([u|r,v|r|c[1]]for r in a)
    bank.extend([d|r|s for d,r in zip(ds,a)]for s in b)
    bank.append([x|u,x|v|c[1],y|ds[0],y|ds[1]|b[1],u|ds[2],v|ds[2]|a[1]])
    return bank


def triangular22v(*,shared=False):
    """22 inputs covering V=A20 B0 C0 or A2 B0 E_C after the Q-pair changes."""
    _,V=triangles()
    V=[_expand(f,2) for f in V]
    out=list(V)
    a={0:Part((2,))}
    a0={0:Part((2,0))}
    a1={0:Part((2,1))}
    a2={0:Part((2,2,1))}
    b={1:S[1]}
    bx,by=[{1:Part((0,),d)} for d in (0,1)]
    c={2:Part((0,))}
    e2={2:Part((2,2,1))}
    if shared:
        for i in (0,1):
            out[12+i]=[r|bx for r in V[i]]+[r|by for r in V[i+2]]
    extras=[[{}],[a],[b],[a|b],[{0:Part((2,),0)},b|{0:E[0]}],[bx,a|by]]
    exits=[Part(w,d)for w in _words(2)for d in (0,1)]
    last=[r|{2:v}for f,v in zip(extras,exits)for r in f]
    bonus=[[r|{2:v}for f,v in zip(extras[i:],exits[6:])for r in f]for i in (0,2,4)]
    nine=[[r|e2 for r in f]for f in extras]+bonus

    def attach(cols,cells,families):
        return [r|{q:Part((),d)for q,d in zip(cols,ds,strict=True)}
                for ds,f in zip(cells,families,strict=True) for r in f]
    def bar(q,ds,families):
        return attach((q,),((d,)for d in ds),families)

    # X=1 needs only F. X=5 needs only B0:1.
    for i in (0,1):
        pool=V[6*i:6*i+6]
        out.append(bar(3,(0,1,2,3,4,6),pool[:1]+[([c],[c|b])[i]]+pool[2:])+
                   bar(3,(5,7),[[r|by for r in V[2*i]],
                       [r|bx for r in V[1+3*i]]+[r|by for r in V[3+2*i]]]))
    last+=bar(3,(3,4,5,6,7),[[e2],[e2|b]]+bonus)
    out.append(bar(4,ALL,V[:8]))
    out.append(bar(4,SEVEN,V[8:]))
    last+=bar(4,(2,3,4),bonus)

    # At Z=1 only H=E_A B0 E_C remains. Seven of its eight C leaves
    # have separate lower projections. The eighth is split on A and B.
    zbank=V[:4]+V[5:]
    out.append(bar(5,ALL,zbank[:1]+[V[4][1:]]+zbank[1:7]))
    hbank=extras[:4]+[extras[5],[a1,a2],[a1|b,a2|b]]
    h=[r|{2:v}for f,v in zip(hbank,exits)for r in f]
    tail={2:exits[7]}
    h.extend([a1|by|tail,{0:Part((2,1,0))}|bx|tail])
    for d,r in enumerate((e2,tail)):
        h.extend([{0:Part((2,2,1),d)}|r,
                  {0:Part((2,1,1),d)}|b|r,
                  {0:Part((2,1,2),d)}|bx|r])
    out.append(bar(5,ALL,zbank[7:8]+[h]+zbank[8:]))
    last+=bar(5,(0,),[[a0]])

    # The remaining Y=1 condition is A20 B0, with X=2 already settled.
    roots=[r|s for r,s in product(({},a,a0),({},b))]
    out[18]+=attach((3,4),product((0,1,3,4,5,6,7),(1,)),
                    [[r]for r in roots[:4]+[by]+roots[4:]])
    # Weak X=5 and Y=4 positions only require B0:1 and C0:1 respectively.
    xx=[c|r for r in roots]+[c|by|r for r in ({},a,a0)]
    yy=[{2:Part((0,),1)}|r for r in roots]
    last+=attach((3,4),product((5,),ALL),[[r]for r in xx[1:]])
    last+=attach((3,4),product((0,1,2,3,4,6,7),(4,)),
                 [[r]for r in yy+[xx[0]]])
    # On F, split six Z planes equally between X and Y.
    face=_face()
    spare=[]
    for q,d,ds in ((3,5,(2,3,4)),(4,4,(5,6,7))):
        grid=list(product([i for i in ALL if i!=d],ds))
        last+=attach((q,5),grid[:-1],face)
        a1_,a2_=grid[-1]
        spare.extend((a1_,j,a2_)if q==3 else(j,a1_,a2_)for j in ALL)
    last+=attach(Q,spare,face[:16])
    # A2 B0 C221 now leaves X=0,2, Y=0,1,5,6,7. X=0 precludes
    # Z=2, and X=2 precludes Y=0,1.
    last+=attach((3,5),[(0,d)for d in ALL if d!=2]+[(2,0),(2,1)],nine)
    last+=attach((4,5),product((5,6,7),(2,3,4)),nine)
    last+=attach(Q,product((2,),(5,6,7),(5,6,7)),nine)
    return out+[last]


def triangular22v_partial(*,shared=False):
    """22 inputs on V, with just A20 B0 C0 unpaid in the last input."""
    _,V=triangles()
    if shared:
        x={1:Part((0,),0)}
        y={1:Part((0,),1)}
        for i in (0,1):
            V[12+i]=[r|x for r in V[i]]+[r|y for r in V[i+2]]
    V=[_expand(f,2) for f in V]
    out=list(V)
    for i,q in enumerate(Q):
        z=Q[(i+1)%3]
        out.append(t.arrow(q,(),ALL,V[:8]))
        out.append(t.arrow(q,(),ALL[:7],V[8:])+
                   [r|{q:Part((),7),z:Part((),j)}
                    for j,f in zip(ALL,V[:8]) for r in f])
    a={0:Part((2,))}
    b={1:S[1]}
    extras=[[{}],[a],[b],[a|b],[{0:Part((2,),0)},b|{0:E[0]}],
            [{1:Part((0,),0)},a|{1:Part((0,),1)}]]
    exits=[Part(w,d)for w in _words(2) for d in (0,1)]
    last=[r|{2:v}for f,v in zip(extras,exits)for r in f]
    bonus=[[r|{2:v}for f,v in zip(extras[i:],exits[6:])for r in f]for i in (0,2,4)]
    # E_C leaves seven X positions and eight each for Y,Z.
    for q in Q:
        ds=SEVEN if q==3 else ALL
        last+=t.arrow(q,(),ds[:3],bonus)
    # Four by five by five remains. Two X positions each for XY and XZ.
    for q,ds in ((4,SEVEN[3:5]),(5,SEVEN[5:])):
        last.extend(r|{3:Part((),d),q:Part((),k)}
                    for (d,k),f in zip(product(ds,ALL[3:]),V[8:]+bonus,strict=True)for r in f)
    return out+[last]


def triangular21u(*,shared=False):
    """21 inputs on U. Add the depth-22 guard at A201 and set cap there."""
    a={0:Part((2,))}
    b={1:S[1]}
    bx={1:Part((0,),0)}
    by={1:Part((0,),1)}
    ax={0:Part((2,0))}
    ay={0:Part((2,1))}
    ayy={0:Part((2,2,1))}
    c={2:S[2]}
    u={2:Part((2,))}
    v={2:Part((2,),0)}
    xa={0:Part((2,0,0))}
    xb={0:Part((2,0,1))}
    xc={0:Part((2,0,2),0)}
    xd={0:Part((2,0,2),1)}
    yc={0:Part((2,2,1),0)}
    yd={0:Part((2,2,1),1)}
    c0={2:Part((1,),0)}
    c1={2:Part((1,),1)}
    low=[
        [{}],[b],[a],[a|b],
        [bx,c|by,xa|u|by,xb|v|by,xc|by,xd|u|by],
        [c,v],
        [a|bx,ax|by,ay|c|by,ayy|by],
        [c|b,a|v],
        [a|c,ax|v],[a|c|b,ax|v|b],
        [ax,ay|c,ayy|c],
        [ax|b,ay|c|b,yc,yd|c],
        [a|c|bx,c0|by,a|c1|by,xa,xb|u|b,xc|b,xd|v],
        [c0|b,a|c1|b,xa|b,xb|v,xc|u|b,xd|v|b],
    ]
    if shared:
        low[4]=[bx,a|by]
        low[6]=[c|bx,xa|u|bx,xb|v|bx,xc|bx,xd|u|bx,ax|by,ay|c|by,ayy|by]
    # X=Q1. The B0:0 branch already has X=5. B0:1 has X=7 on C1.
    # Thus every dynamic 5/7 pair only owes a residual A20,B0:1,C2:0.
    x7={3:Part((),7)}
    x5={3:Part((),5)}
    ords=[
        [{}],[b],[a],[a|b],
        [c,v],[c|b,a|v],[c0|b,a|c1|b,ax|v],
        [ax,ay|c,ayy],[ax|b,ay|c|b,ayy|b],
        [a|c,xa|u,xb|v,xc|u,xd|v],
        [a|c|b,xa|u|b,xb|v|b,xc|u|b,xd|v|b],
    ]
    plain=(0,2,3,4,6)
    out=list(low)
    for k in (0,5):
        out.append(t.arrow(3,(),plain,ords[k:k+5]))
    out[14]+=[bx|x7,a|by|x5,ax|by|v]
    out[15]+=[r|bx|x7 for r in (ax,ay|c,ayy|c)]
    out[15]+=[r|by|x5 for r in (c,xa,xb|v,xc,xd|u)]
    out[15]+=[ax|by|v|x7]
    for k in (0,7):
        out.append(t.arrow(5,(),SEVEN,low[k:k+7]))
    out.append(t.arrow(4,(),ALL,low[:8]))
    out.append(t.arrow(4,(),ALL[:6],low[8:])+
               [r|{4:Part((),i),5:Part((),j)}
                for (i,j),f in zip(product(ALL[6:],SEVEN),low)for r in f])
    last=t.arrow(3,(),(0,),ords[10:])
    last+=[a|c|bx|x7,c0|by|x5,a|c1|by|x5,ax|v|b|x7]
    last+=[xa|v|b,{0:Part((2,0,1),0)}|x5,
           {0:Part((2,0,1),1)}|b|x5,xc|by|v,xd|by|v|x5]
    for ds in (product((2,3),[None],SEVEN),
               list(product((4,),ALL,[None]))+list(product((6,),ALL[:6],[None])),
               product((6,),ALL[6:],SEVEN)):
        last.extend(r|{q:Part((),d)for q,d in zip(Q,cell) if d is not None}
                    for cell,f in zip(ds,low,strict=True) for r in f)
    return out+[last]


def triangles():
    """Two triangular targets sharing A2 B0 after deleting A20 B0.
    U contains C1 and also A20 C2:0. V contains C2:1 and also A20 C0.
    Both use the pure guard A(20,2,...,2) of length 16.
    """
    a={0:Part((2,))}
    ax={0:Part((2,0))}
    ay={0:Part((2,1))}
    ayy={0:Part((2,2,1))}
    b={1:S[1]}
    bx={1:Part((0,),0)}
    by={1:Part((0,),1)}
    c={2:S[2]}
    d={2:Part((0,))}
    u={2:Part((2,))}
    v={2:Part((2,),0)}
    w={2:E[2]}
    xa={0:Part((2,0,0))}
    xb={0:Part((2,0,1))}
    xc={0:Part((2,0,2),0)}
    xd={0:Part((2,0,2),1)}
    yc={0:Part((2,2,1),0)}
    yd={0:Part((2,2,1),1)}
    c0={2:Part((1,),0)}
    c1={2:Part((1,),1)}
    # On A2, only A20,A21,A221 remain. Split the first two
    # ternary descendants of A20 and then use binary exits under A202.
    U=[
        [{}],[b],[bx,a|by],[a],[a|b],
        [a|c,v],[c,a|v],[c|b,ax|v],
        [c|bx,ax|v|bx,ax|by,ay|c|by,ayy|c|by],
        [c0|b,a|c1|b,ax|v|b],
        [ax,ay|c,ayy|bx,yc|by,yd|c|by],
        [ax|b,ay|c|b,yc,yd|c],
        [a|c|bx,c0|by,a|c1|by,xa,xb|v,xc|b,xd|v],
        [a|c|b,xa|b,xb|v|b,xc|u|b,xd|v|b],
    ]
    basis=[[{}],[d,w],[a],[ax|d,a|u],[ax,ay|w,ayy|w],
           [xa,xb|d,a|w,xc,xd|d]]
    V=basis+[[r|b for r in f]for f in basis]
    for f,g in zip(basis[::2],basis[1::2]):
        V.append([r|bx for r in f]+[r|by for r in g])
    return U,V


def triangular20():
    U,_=triangles()
    out=list(U)
    for q in (3,5):
        for k in (0,7):
            out.append(t.arrow(q,(),SEVEN,U[k:k+7]))
    out.append(t.arrow(4,(),ALL,U[:8]))
    out.append(t.arrow(4,(),ALL[:6],U[8:])+
               [r|{4:Part((),i),3:Part((),j)}
                for (i,j),f in zip(product(ALL[6:],SEVEN),U)for r in f])
    return out


def triangular21v():
    _,V=triangles()
    out=list(V)
    for i,q in enumerate(Q):
        z=Q[(i+1)%3]
        out.append(t.arrow(q,(),ALL,V[:8]))
        out.append(t.arrow(q,(),ALL[:7],V[8:])+
                   [r|{q:Part((),7),z:Part((),j)}
                    for j,f in zip(ALL,V) for r in f])
    return out


def mixed(axis,middle=None,*,wide=None):
    """E at axis, L at middle, S elsewhere. Keep Q=1 covered on both L and S."""
    if middle is None:
        middle=(axis+1)%3
    if wide is None:
        wide=(4,3,5)[axis]
    return _build(axis,middle,wide)


def single(axis,*,wide=None):
    """E at axis, S elsewhere. Keep Q=1 covered on each S."""
    if wide is None:
        wide=(4,3,5)[axis]
    return _build(axis,None,wide)


# Effective Q positions 1..5 denote fixed exits 0,1,2,3,5. Position zero
# denotes the only still live exit among 4 and 7, determined by the first
# binary exit below the opposite shallow letter on U.
def flip_opposite(row):
    """Modify the exits 6,7 of the single-quadratic shallow-pair groups."""
    if not row or max(row) not in Q or len(set(row).intersection(Q))!=1:
        return row
    q=max(row)
    if row[q].exit not in (6,7):
        return row
    u,a,v,b,w=t.PAIR[q-3]
    if w not in row or row[w].word or row[w].exit is None:
        return row
    if row[q].exit==6:
        return row|{w:Part((),t.H[w] if v in row else 1-t.H[w])}
    if u in row and row[u].word==(a,) and row[u].exit is not None:
        return row|{u:Part((a,),int(v not in row)),w:Part((),1-t.H[w])}
    return row|{w:Part((),t.H[w])}


def opposite(_extra=False):
    """23 inputs on (A0,B1,C0) after flip_opposite, including the unit."""
    signs=[1-h for h in t.H]
    roots=[Part((h,)) for h in signs]
    xyz=[t.PAIR[q-3][0] for q in Q]
    initial=t.low_bank(roots)
    initial.append([{i:Part(roots[i].word,d), j:Part(roots[j].word,d)}
                    | ({k:roots[k]} if d else {})
                    for i,j,k in ((0,1,2),(0,2,1),(1,2,0)) for d in (0,1)])
    result=initial+[[] for _ in range(8)]
    first=15
    before,last=21,22
    used={}

    def add(idx,cell,values,tests):
        # The subset of binary (depth >=2) labels is tests. Its complementary
        # axes supply 2^(3-|tests|) distinct choices of ancestors.
        key=(tuple(sorted(cell)),tuple(sorted(tests)))
        pos=used.get(key,0)
        others=[j for j in range(3) if j not in tests]
        assert pos<1<<len(others)
        used[key]=pos+1
        r={j:roots[j] for i,j in enumerate(others) if (pos>>i)&1}
        r.update({j:Part(roots[j].word,values[j]) for j in tests})
        for i,d in cell.items():
            digit=(7,4)[values[xyz[i]]] if d==0 else (None,0,1,2,3,5)[d]
            r[Q[i]]=Part((),digit)
        result[idx].append(r)

    def two(idx,cell,p):
        for b in (0,1):
            add(idx,cell,{p:b},[p])

    def full(axis,items):
        # At most two entries depend on axis. Each of the remaining entries
        # is covered by one of eight direct or four unrelated binary inputs.
        u=xyz[axis]
        other=[j for j in range(3) if j!=u]
        special=[(k,c) for k,c in items if not c[axis]]
        ordinary=[(k,c) for k,c in items if c[axis]]
        assert len(special)<=2 and len(ordinary)<=12
        for idx,cell in special:
            two(idx,cell,u)
        for idx,cell in ordinary[:8]:
            add(idx,cell,{},[])
        for (idx,cell),p in zip(ordinary[8:],other*2):
            two(idx,cell,p)

    for i in range(3):
        u=xyz[i]
        items=[(first+2*i+k,{i:d}) for k in range(2) for d in range(6)]
        idx=before if i in (0,1) else last
        items.extend((idx,{i:d}) for d in range(1,3))
        full(i,items)
        for b,v in enumerate(j for j in range(3) if j!=u):
            for c in (0,1):
                add(idx,{i:0},{u:b,v:c},[u,v])

    # The seventh family has a 3 x 3 hole on X,Y, independent of Z.
    full(0,[(before,{0:a,1:b}) for a,b in product((3,4,5),repeat=2)])
    # The eighth has three remaining Z positions. Use X for two, Y for one.
    full(0,[(last,{0:a,2:b}) for a,b in product(range(6),(3,4))])
    full(1,[(last,{1:a,2:5}) for a in range(6)])
    if _extra:
        x,y,z=xyz
        # Repack the fifteenth binary input on four edges of the cube.
        result[14]=[]
        result.append([])
        for b in (0,1):
            add(14,{}, {x:0,y:b}, (x,y))
            add(14,{}, {x:1,z:b}, (x,z))
            add(23,{}, {y:0,z:b}, (y,z))
        add(23,{}, {x:1,y:1,z:1}, (x,y,z))
        # Only y=1 and (x,z) != (1,1) remain. A label on y alone
        # now pays for a complete cell. Use the three remaining points
        # in the XZ plane as a substitute for one ordinary input.
        def yz(cell):
            for b in (0,1):
                add(23,cell,{y:1,z:b},(y,z))

        def xy(cell):
            for b in (0,1):
                add(23,cell,{y:1,x:b},(x,y))

        def three(cell):
            for b in (0,1):
                add(23,cell,{x:0,y:1,z:b},(x,z))
            add(23,cell,{x:1,y:1,z:0},(x,y,z))

        def ordinary(cells,direct,ys,bs):
            cells=iter(cells)
            for _ in range(direct):
                add(23,next(cells),{},())
            for _ in range(ys):
                add(23,next(cells),{y:1},(y,))
            for p in bs:
                two(23,next(cells),p)
            return list(cells)

        yz({0:5})
        three({1:0})
        xy({2:5})
        # Residual 5 x 5 x 5: two Y planes by XY, then three Y
        # planes on four Z digits by YZ, then Z=4 by XZ.
        for b in (4,5):
            two(23,{0:0,1:b},x)
        cells=[{0:a,1:b} for a,b in product(range(1,5),(4,5))]
        a,b,c=ordinary(cells,0,4,[z])
        xy(a)
        yz(b)
        three(c)
        for b in (1,2):
            two(23,{1:b,2:0},z)
        yz({1:3,2:0})
        cells=[{1:a,2:b} for a,b in product(range(1,4),repeat=2)]
        a,b=ordinary(cells,3,2,[x,x])
        xy(a)
        three(b)
        xy({0:0,2:4})
        cells=[{0:a,2:4} for a in range(1,5)]
        a,=ordinary(cells,0,2,[z])
        three(a)
    return result


def opposite24():
    """A ninth quadratic input using the unused faces of the binary cube."""
    return opposite(_extra=True)


def flip_both(row):
    """Keep the opposite arrangement, and give each shallow H a dynamic slot."""
    r=flip_opposite(row)
    if not r or max(r) not in Q or len(set(r).intersection(Q))!=1:
        return r
    q=max(r)
    u,a,v,b,w=t.PAIR[q-3]
    if r[q].exit==7 and w in r and v in r and r[v].word==(b,) and r[v].exit is not None:
        return r|{v:Part((b,),int(u not in r))}
    return r


def shallow23(_extra=False):
    """Cyclic conjugate of opposite(): dynamic 4,7 becomes 5,7 for V."""
    relabel=(0,6,2,3,5,4,1,7)
    def rotate(row):
        out={}
        for p,v in row.items():
            if p<3:
                u=(p+1)%3
                out[u]=Part((t.H[u],),v.exit)
            else:
                out[p]=Part((),relabel[v.exit])
        return out
    return [[rotate(r) for r in f] for f in opposite(_extra)]


def shallow24():
    """Cyclic conjugate of opposite24()."""
    return shallow23(_extra=True)


def single27(axis):
    """27 inputs on a single deep letter after flip_both, no new guards."""
    bank=e.deep((axis,))[:18]
    out=list(bank)
    wide=(4,3,5)[axis]
    for i,q in enumerate(p for p in Q if p!=wide):
        v=t.PAIR[q-3][2]
        def binary(f):
            return all(v in r and r[v].word==S[v].word and r[v].exit is not None for r in f)
        dynamic=[f for f in bank if binary(f)]
        ordinary=[f for f in bank if not binary(f)]
        assert len(dynamic)==3 and len(ordinary)==15
        for k in range(3):
            f=t.arrow(q,(),(0,2,3,4,6),ordinary[5*k:5*k+5])
            # At binary zero the other row already covers 5; at one it covers 7.
            f.extend(r|{q:Part((),7 if r[v].exit==0 else 5)} for r in dynamic[k])
            out.append(f)
    out.extend(t.arrow(wide,(),ALL,bank[i:i+8]) for i in (0,8))
    # Three remaining wide planes per narrow axis use disjoint supports.
    extra=t.arrow(wide,(),ALL[:2],bank[16:])
    for d,f in zip(ALL[2:],out[18:24],strict=True):
        extra.extend(r|{wide:Part((),d)} for r in f)
    return out+[extra]
