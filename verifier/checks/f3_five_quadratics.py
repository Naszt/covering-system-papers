"""Exploratory five-cubic low partition and initial inputs only."""
from verify_f3_seven_cubics import *
from itertools import product
import verify_f3_six_cubics as v
from verify_f3_six_cubics import mi
def cap(p,w):return 22 if p==0 and w==(2,0,1) else v.cap(p,w)
def base5():
    base=[]
    for i,r in enumerate(skeleton()):
        if i in (0,6):
            base+=old.trim(r)
            continue
        r=mi.flip_both(r)
        if i in (132,133,135,136,138,139):
            q=max(r)
            assert r[q].exit in (0,1)
            r=r|{q:Part((),1-r[q].exit)}
        base.append(r)
    base+=[{4:Part((),0),5:Part((),0)}]
    for p in range(3):base+=mi.extra_guards(p)
    base+=[{0:Part((2,0)+(2,)*14)}]
    # Adjust double quadratic supports without removing any EEE cells.
    def move(i,j,k,proj):
        base[i]=proj|{j[0]:Part((),j[1]),k[0]:Part((),k[1])}
    move(143,(3,2),(4,0),{})
    move(26,(3,2),(4,1),{1:S[1]})
    move(27,(3,3),(4,0),{2:v.B[2]})
    move(28,(3,6),(4,3),{1:Part((2,)),2:L[2]})
    base[147]={3:Part((),0),5:Part((),0),2:S[2]}
    del base[151:161]
    for d,f in enumerate(d26(5)[:5]+d26(5)[7:9],1):
        base.extend(r|{3:Part((),1),4:Part((),d),5:Part((),0)}for r in f)
    base.append({0:Part((2,0,1)+(2,)*19)})
    used=v.projection_index(base)[frozenset(Q)]
    spare=[a for a in product(range(3),repeat=3)if a not in used]
    cells=[(6,7,d)for d in range(3,8)]+[(7,d,k)for k in (7,3) for d in range(3,8)]
    for a,ds in zip(spare,cells,strict=True):
        base.append({p:Part((2,))if j==1 else E[p] for p,j in enumerate(a)if j}|
                    {p:Part((),d)for p,d in zip(Q,ds)})
    return base
def goals5():
    groups=[
    [S], [old.parent(1,0)], [[L[0],E[1],S[2]]], [[S[0],L[1],E[2]]],
    [[Part((2,)),S[1],S[2]],[Part((2,0)),S[1],Part((2,),0)]],
    [old.parent(2,0)],
    [[Part((2,0)),S[1],Part((0,))],[Part((2,)),S[1],E[2]]],
    [v.B]]
    return [[dict(enumerate(parts)) if isinstance(parts,list) else parts for parts in g]for g in groups]


def mixed_rev(axis):
    # (L,E,S) cyclic. The S-axis pairs with the L-axis under q.
    mid,y=(axis+2)%3,(axis+1)%3
    q=next(z for z in Q if t.PAIR[z-3][2]==y)
    a,b=[z for z in Q if z!=q]
    regular,low=mi._bundles(axis,mid)
    def binary(f):return all(r.get(y,ROOT).exit is not None for r in f)
    bank=[f for f in regular if not binary(f)]+[f for f in regular if binary(f)]
    assert len(bank)==15 and all(map(binary,bank[12:]))
    # 15 direct + 2 q groups + 2 a,b groups + two a,b groups short by one + 1.
    exits=[Part(w,d) for w in mi._words(axis) for d in (0,1)]
    exits.sort(key=lambda x: x.word[-1]==2)
    def addex(ds):return [r|{axis:v}for f,v in zip(low,ds)for r in f]
    bonus=addex(exits[5:])
    pos={}
    def use(pat):
        src=tuple(sorted(pat))
        idx=pos.get(src,0)
        dyn=pat.get(q)==-1
        key=(src,dyn)
        j=pos.get(key,0)
        pos[key]=j+1
        if q in pat:assert j<(3 if dyn else 13)
        return [r|{p:Part((),(7,5)[r[y].exit] if k==-1 else k)for p,k in pat.items()}for r in (bonus if q in pat and j==12 else bank[12*dyn+j])]
    def collect(pats):return [r for pat in pats for r in use(pat)]
    n=(0,2,3,4,6,-1)
    result=bank+[collect([{q:k}for k in n])for _ in range(2)]
    for p in [a,b]:
        result.append(collect([{p:k}for k in ALL]))
        result.append(collect([{p:k}for k in ALL[:7]]+[{q:k,p:7}for k in n]))
    result.append(addex(exits[:5])+collect([{q:k}for k in (0,2,-1,3)]+
                          [{q:j,p:k}for j,p in ((4,a),(6,b))for k in ALL]))
    return result

def d26(q=4,prefer=True):
    # q=4 or 5 is fixed at first digit zero. The other quadratic widths are 7 and 8.
    u,a,v0,b,w=t.PAIR[q-3]
    x={v0:Part((b,))};y={u:Part((a,))}
    X=[{v0:Part((b,),d)} for d in range(2)]
    Y=[{u:Part((a,),d)} for d in range(2)]
    z={w:L[w]};h={w:Part((),1-t.H[w])}
    # 9 exact low groups. Leave both terms containing X and Y.
    if not prefer:x,y,X,Y,z,h=y,x,Y,X,h,z
    common=[[{}],[x],[y],[x|y],[z,y|h],[x|z,x|y|h],
            [X[0],X[1]|y],[Y[0],Y[1]|x]]
    bank=common[:5]+[[x|z,x|Y[0]|h,Y[1]|h],[X[0]|y|z,x|y|h,X[1]|z]]+common[6:]
    start=bank+[[r|{q:Part((0,))}for r in f]for f in bank]
    p,r=3,9-q
    six=(0,1,4,5,6,7)if q==4 else tuple(range(2,8))
    seven=tuple(range(1,8))
    result=e.crossing(start,[(p,six),(r,seven)])
    assert len(result)==24
    # The eighth second-level digit gives the 25th input.
    def side(d):return {q:Part((0,),d)}
    result.append([row|side(d) for d,f in enumerate(common)for row in f])
    # Six of the eight binary cells (X,Y,z) are settled without any auxiliary.
    last=[X[0]|Y[0], X[0]|Y[1]|z, X[1]|Y[0]|{q:Part((0,))},
          X[0]|Y[1]|h|{q:Part((0,))}]
    xy=X[1]|Y[1]
    for j,ds in ((p,six),(r,seven)):
        last.extend([xy|{j:Part((),ds[0])},xy|{j:Part((),ds[1]),q:Part((0,))},
                     xy|z|{j:Part((),ds[2])},xy|h|{j:Part((),ds[2]),q:Part((0,))}])
    last.extend([X[1]|z|side(0), X[1]|y|h|side(0),Y[1]|z|side(1),x|Y[1]|h|side(1),xy|side(2)])
    residual=[a|b for a in ({},x,X[1])for b in ({},y,Y[1])]
    narrow=[[u] for u in residual]+[[a|z,b|h] for a,b in zip(residual[::2],residual[1::2])]
    for j,ds,positions in ((p,six[3:],(3,4,5,6)),(r,seven[3:],(7,))):
        last.extend(row|side(d)|{j:Part((),digit)}
                    for (d,digit),f in zip(product(positions,ds),narrow)for row in f)
    return result+[last]

base=base5()
low=[r for r in base if max(r)<6]+list(m.panels())
def check(rows):
    return t.check_finite_union(rows,DEG[:6],cap)
all_deep=[dict(enumerate(E))|{3:Part((),j)} for j in range(3,6)]

def covered(family,goal):
    if {} in family:return True
    try:
        for x in goal:check(low+complement(x)+family)
    except AssertionError:return False
    return True
def b5():
    return [mi.shallow24(),d26(4,True),mixed_rev(1),mixed_rev(2),mi.triangular21u(),d26(5,True),mi.triangular21v(),mi.opposite24()]
def test5(b):
    print(list(map(len,b)))
    for i,(g,col)in enumerate(zip(goals5(),b)):
        for j,f in enumerate(col):
            assert covered(f,g),(i,j)
        print(i,[sum(covered(f,g) for f in pool[1:]if not any(set(r)&set(Q) for r in f)) for pool in b])
    rows=base+[r for i,col in enumerate(b,6)for r in t.arrow(i,(),range(len(col)-1),col[1:])]
    print(t.inspect(rows,DEG,cap))
    nums=[tuple(t.limits(i,row.get(i,ROOT),cap)[0]for i in range(3))for row in rows
          if sum(t.limits(i,v,cap)[0]*DEG[i]for i,v in row.items())==3]
    print('cubic exponents',nums)
    assert sorted(nums)==[(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1)]
if __name__=="__main__":
    print(check(low+[x for g in goals5() for x in g]+all_deep))
    test5(b5())

