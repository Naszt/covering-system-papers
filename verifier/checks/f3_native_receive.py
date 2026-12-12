"""Transfers to the triangular V column using the four C-deep SLE projections."""
import f3_mixed_inputs as mi
from verify_f3_seven_cubics import Part, E, S

def split_v():
    """20 full V projections and four F-only projections, disjoint."""
    a={0:Part((2,))}
    ax={0:Part((2,0))}
    ay={0:Part((2,1))}
    ayy={0:Part((2,2,1))}
    b={1:S[1]}
    bx={1:Part((0,),0)}
    by={1:Part((0,),1)}
    d={2:Part((0,))}
    u={2:Part((2,))}
    w={2:E[2]}
    xa={0:Part((2,0,0))}
    xb={0:Part((2,0,1))}
    xc={0:Part((2,0,2),0)}
    xd={0:Part((2,0,2),1)}
    yc={0:Part((2,2,1),0)}
    yd={0:Part((2,2,1),1)}
    v=[
        [{}],[b],[a],[a|b],[bx,a|by],
        [a|w,a|d|bx,xa|by,xb|d|by,xc|by,xd|d|by],
        [ax|d,w],[ax|d|b,w|b],
        [ax|d|bx,w|bx,ax|by,ay|w|by,ayy|w|by],
        [ax,ay|w,ayy|w],
        [xa,xb|d,a|w|b,xc,xd|d],
        [xa|b,xb|d|b,u|bx,a|w|by,xc|b,
         {0:Part((2,0,2)),2:Part((0,),0)}|b,xd|{2:Part((0,),1)}],
        [ax|b,ay|w|b,yc|u|b,yd|w|b],
    ]
    f=[[d],[d|b],[a|d],[a|d|b]]
    full=[mi._expand(fam,2) for fam in v]+mi.triangular22v()[15:]
    # On the fifth C-leaf split A2 into A20 and the two E_A cylinders.
    t={2:Part((2,1,2),0)}
    assert full[-1][4:6]==[{0:Part((2,),0)}|t,b|{0:E[0]}|t]
    full[-1][4:6]=[ax|b|t,ay|t,ayy|t]
    return full,f

def split_e():
    """21 full V projections and two C-deep projections."""
    a={0:Part((2,))}
    ax={0:Part((2,0))}
    ay={0:Part((2,1))}
    ayy={0:Part((2,2,1))}
    b={1:S[1]}
    bx={1:Part((0,),0)}
    by={1:Part((0,),1)}
    d={2:Part((0,))}
    u={2:Part((2,))}
    w={2:E[2]}
    xa={0:Part((2,0,0))}
    xb={0:Part((2,0,1))}
    xc={0:Part((2,0,2),0)}
    xd={0:Part((2,0,2),1)}
    v=[
        [{}],[b],[a],[a|b],
        [bx,ax|by,ay|w|by,ayy|w|by],
        [d|bx,w|bx,a|by],
        [a|d,a|w],
        [ax|d,u],[ax|d|b,u|b],
        [a|u|b,ax|d|bx,xa|by,xb|d|by,xc|by,xd|d|by],
        [ax,ay|w,ayy|w],[ax|b,ay|w|b,ayy|w|b],
        [xa,xb|d,xc,xd|d,a|u|bx,a|w|by],
        [xa|b,xb|d|b,xc|b,xd|d|b,a|w|b],
    ]
    full=[mi._expand(f,2)for f in v]+mi.triangular22v()[15:]
    return full,[mi._expand([w],2),mi._expand([w|b],2)]


def receive_v(donor,donor_bank,prior=(),*,check=None):
    """One extra V input. For D2 use the bank returned by d2_hit().

    donor is the zero-based column index, 3 for SLE or 1 for D2.
    prior contains one earlier full transfer for SLE, two for D2.
    check, if supplied, is the external checker for each projected T digit.
    """
    if donor==3:
        full,limited=split_v()
        all_hit={1}
        other_hit=(5,6,10,11) if len(donor_bank)==23 else (4,5,8,9)
        assert len(prior)==1
    else:
        assert donor==1 and len(prior)==2
        full,limited=split_e()
        all_hit={4}
        other_hit=(2,8)
    partial=dict(zip(other_hit,limited,strict=True))
    pool=iter(full+list(prior))
    out=[]
    tag=donor+6
    for k in range(1,27):
        if k in all_hit:
            family=[]
        elif k in partial:
            family=partial[k]
        else:
            family=next(pool)
        assert not any(tag in r for r in family)
        if check is not None and (k in all_hit or k in partial):
            check(donor_bank[k]+family)
        out.extend(r|{tag:Part((),k-1)} for r in family)
    assert next(pool,None) is None
    return out


def d2_hit(orig):
    """Repack the last binary input of D2 to supply F at index 8."""
    bank=list(orig)
    x={0:S[0]}
    y={2:Part((0,))}
    u,v=[{0:Part((1,),d)} for d in (0,1)]
    w,h=[{2:Part((0,),d)} for d in (0,1)]
    r,s=[{1:Part((),d)} for d in (0,1)]
    q={4:Part((0,))}
    def side(d):return {4:Part((0,),d)}
    assert orig[8]==[w,x|h] and orig[25][1]==u|h|r
    bank[8]=orig[8]+[{0:Part((2,0))}|h|r]
    # With h fixed, the remaining (A,B) choices are (v,r), (v,s), (u,r).
    # Any of v with u|r, or r with v|s, covers the three.
    last=[u|w,v|w|q,u|h|s|q]
    for p,ds in ((3,(1,4)),(5,(1,3))):
        for d,tag in zip(ds,({},q)):
            last.extend(t|{p:Part((),d)}|tag for t in (v|h,u|h|r))
    last.extend([h|r|side(0),v|s|side(0), x|h|r|side(1),v|y|s|side(1),
                 v|h|side(2),u|h|r|side(2)])
    pool=[[a|b] for a in ({},x) for b in ({},y,h)]
    pool.extend([v|b,u|b|r] for b in ({},y,h))
    pool.extend([a|b|r,a|c|s] for a,b,c in (({}, {},y),(x,{},h)))
    assert len(pool)==11
    # Three secondary digits on four X values and two on five Z values.
    # The missing twelfth X strip uses five XZ pairs.
    ds=(0,5,6,7)
    es=(2,4,5,6,7)
    items=[(k,{3:Part((),d)})for k in (3,4,5)for d in ds]
    for (k,t),fam in zip(items,pool):
        last.extend(a|side(k)|t for a in fam)
    items=[(k,{5:Part((),d)})for k in (6,7)for d in es]
    for (k,t),fam in zip(items,pool):
        last.extend(a|side(k)|t for a in fam)
    for d,fam in zip(es,pool):
        last.extend(a|side(5)|{3:Part((),7),5:Part((),d)} for a in fam)
    bank[25]=last
    return bank


def face_tail():
    """26 disjoint inputs on A20 B0 C0:1. Q3=1 is paid by A2:0."""
    a=({}, {0:Part((2,))},{0:Part((2,0))})
    b=({}, {1:S[1]})
    c=({}, {2:Part((0,))},{2:Part((0,),1)})
    direct=[[r|s|u]for r in a for s in b for u in c]
    more=[]
    for p,w,others in ((0,(2,0),[s|u for s in b for u in c]),
                       (1,(0,),[r|u for r in a for u in c])):
        more.extend([x|{p:Part(w,0)},y|{p:Part(w,1)}]
                    for x,y in zip(others[::2],others[1::2]))
    last=mi.t.arrow(5,(),mi.SEVEN,direct[:7])
    return direct+more+[last]


def assisted_d2(donor_bank,prior,*,extra=4):
    """The third transfer with T_extra available jointly with T6 and T1."""
    out=receive_v(1,donor_bank,prior)
    for r in mi.t.arrow(6+extra,(),range(26),face_tail()):
        out.append(r|{7:Part((),7)})
    return out
