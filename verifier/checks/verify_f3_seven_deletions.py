"""Haar bounds and deletion witnesses for the seven-cubic template."""
from collections import Counter, defaultdict
from fractions import Fraction
import verify_f3_seven_cubics as s
from verify_f3_seven_cubics import t, m, Part, DEG, ROOT


def remove_seven(rows):
    keep,removed=[],[]
    for r in rows:
        if sum(DEG[p]*t.limits(p,v,m.cap)[0] for p,v in r.items())>3:
            keep.append(r)
            continue
        fixed={}
        for p,v in sorted(r.items()):
            if v.exit is None:
                fixed[p]=v
            else:
                fixed[p]=Part(v.word+(v.exit,))
                keep.append(r|fixed|{p:Part(v.word+(2,),v.exit)})
        removed.append(fixed)
    assert len(removed)==7
    return keep,removed


def atoms(p,rows,depth):
    # Group actual depth-d words by their membership in all cylinders.
    N=3**DEG[p]
    children=defaultdict(set)
    bits=defaultdict(int)
    for j,r in enumerate(rows):
        v=r.get(p,ROOT)
        words=[v.word] if v.exit is None else [
            v.word+(N-1,)*a+(v.exit,)
            for a in range(m.cap(p,v.word)-len(v.word))]
        for word in words:
            assert len(word)<=depth
            bits[word]|=1<<j
            for i,d in enumerate(word):children[word[:i]].add(d)
    freq=Counter()
    def visit(w,b):
        b|=bits[w]
        if len(w)==depth:
            freq[b]+=1
            return
        if len(children[w])<N:
            freq[b]+=(N-len(children[w]))*N**(depth-len(w)-1)
        for d in children[w]:
            visit(w+(d,),b)
    visit((),0)
    assert sum(freq.values())==N**depth
    return freq


def stats(rows,targets,pools,depths,lower):
    keep,removed=remove_seven(rows)
    # An event is a single six-axis row, or a guaranteed exit on one higher axis.
    events=[]
    ev=[]
    if lower:
        # Every extra quartic digit comes from a helper. Exclude it.
        for i,pool in enumerate(pools):
            for d in range(len(pool),81):
                ev.append((14+i,d))
                events.append({})
        # The main cubic of any mixed helper is identified by the final
        # input digit. For the all-deep blocks the outer index is recorded.
        reserved=set()
        banks=s.banks0()
        for z,pool in enumerate(banks,6):
            reserved.update((z,d) for d in range(len(pool)-1,26))
        _,_,modules=s.donors({})
        mods=[]
        s.fill7(s.skeleton()+modules,mods)
        for _,z,added,_,_ in mods:
            for r in added:
                if sum(p>=6 for p in r)>1:reserved.add((z,r[z].exit))
        for h in sorted(reserved):
            ev.append(h)
            events.append({})
    for r in keep+m.guards(targets):
        higher=[p for p in r if p>=6]
        if len(higher)>1:
            assert not lower or any((p,r[p].exit) in reserved for p in higher)
            continue
        if higher:
            p,=higher
            if r[p].exit is None:
                assert r[p].word==(26,26) and len(r)==1
                continue
            assert not r[p].word
            ev.append((p,r[p].exit))
        else:
            ev.append(None)
        events.append(r)
    for i,pool in enumerate(pools):
        for d,f in enumerate(pool[:81]):
            for r in f:
                if lower or all(p<6 for p in r):
                    ev.append((14+i,d))
                    events.append(r)
    # If a high label has already been excluded, omit its other rows.
    if lower:
        # Removing T conditions on an R row can leave an unconditional hit.
        pairs={(h,frozenset((p,v) for p,v in r.items() if p<6))
               for h,r in zip(ev,events)}
        banned={h for h,r in pairs if not r}
        assert None not in banned
        ev,events=map(list,zip(*[(h,dict(r)) for h,r in pairs if not r or h not in banned]))
    n=len(ev)
    events.extend(removed)
    masks=[atoms(p,events,d) for p,d in enumerate(depths)]
    print('atoms',list(map(len,masks)),flush=True)
    def join(cols,restrict):
        states={(1<<len(events))-1:1}
        for col in cols:
            nxt=Counter()
            for b,f in col.items():
                for a,g in states.items():
                    key=b&a
                    if not restrict or key>>n:nxt[key]+=f*g
            states=nxt
        return states
    abc=join(masks[:3],True)
    qq=join(masks[3:],False)
    print('dimensions',len(abc),len(qq),flush=True)
    return abc,qq,ev


def measure(abc,qq,ev,depths):
    import numpy as np
    n=len(ev)
    # Transpose the binary incidence matrix of the quadratic coordinates.
    w=(n+7)//8
    packed=np.frombuffer(b''.join(((x&((1<<n)-1)).to_bytes(w,'little')) for x in qq),np.uint8)
    flags=np.unpackbits(packed.reshape(len(qq),w),axis=1,bitorder='little')[:,:n].T
    cols=[int.from_bytes(r,'little') for r in np.packbits(flags,axis=1,bitorder='little')]
    counts=[0]*7
    wt=list(qq.values())
    b=(len(qq)+7)//8
    for x,freq in abc.items():
        i=(x>>n).bit_length()-1
        assert x>>n==1<<i
        z=x&((1<<n)-1)
        hit=defaultdict(int)
        while z:
            bit=z&-z
            j=bit.bit_length()-1
            hit[ev[j]]|=cols[j]
            z-=bit
        # High digits use disjoint cylinders on a given axis.
        ids=defaultdict(list)
        for key,a in hit.items():
            if key is not None:ids[key[0]].append(a)
        arr=np.empty((26,len(qq)),np.uint64)
        ok=np.unpackbits(np.frombuffer(hit[None].to_bytes(b,'little'),np.uint8),
                         bitorder='little',count=len(qq))==0
        for p in range(6,32):
            width=26 if p<14 else 81
            masks=ids[p]
            if not masks:
                arr[p-6]=width
                continue
            buf=np.frombuffer(b''.join(a.to_bytes(b,'little') for a in masks),np.uint8)
            k=np.unpackbits(buf.reshape(len(masks),b),axis=1,
                            bitorder='little',count=len(qq)).sum(axis=0,dtype=np.uint16)
            assert k.max()<=width
            arr[p-6]=width-k
        # At most nine factors, each <=81, fit in one unsigned 64-bit word.
        a1,a2,a3=[a.prod(axis=0,dtype=np.uint64).tolist() for a in (arr[:8],arr[8:17],arr[17:])]
        counts[i]+=freq*sum(u*v*w*t for u,v,w,t,h in zip(a1,a2,a3,wt,ok.tolist()) if h)
    low=3**sum(d*DEG[p] for p,d in enumerate(depths))
    return [Fraction(c*28**8,low*729**8*81**18) for c in counts]

def witnesses(rows,targets,pools):
    keep,removed=remove_seven(rows)
    def match(r,words):
        for p,v in r.items():
            w=words[p]
            if w[:len(v.word)]!=v.word:
                return False
            if v.exit is not None:
                seg=w[len(v.word):m.cap(p,v.word)]
                if next((a for a in seg if a!=3**DEG[p]-1),None)!=v.exit:
                    return False
        return True

    for fixed in removed:
        lin=[fixed.get(p,ROOT).word+(0,)*20 for p in range(3)]
        abc=[(3,3,3),(3,3,3),(3,4,3),(3,3,3),(3,5,4),(3,3,3),(3,3,3)][removed.index(fixed)]
        w=lin+[(a,)*5 for a in abc]+[(25,25)]*8
        rr=[1]*18
        assert match(fixed,w) and not any(match(r,w) for r in keep+m.guards(targets))
        assert all(0<=j<min(81,len(pool)) and not any(match(r,w) for r in pool[j])
                   for j,pool in zip(rr,pools,strict=True))
        print([''.join(map(str,a[:2])) for a in lin],[x[0] for x in w[3:6]],w[6][0],rr)


if __name__=="__main__":
    rows,targets=s.build()
    pools=[m.build_bank(rows,b) for b in targets]
    witnesses(rows,targets,pools)
    depths=(9,16,18,4,4,4)
    for lower in (True,False):
        abc,qq,ev=stats(rows,targets,pools,depths,lower)
        print("events",len(ev),flush=True)
        x=measure(abc,qq,ev,depths)
        print("lower" if lower else "upper", [float(a) for a in x])
        print(sum(x),float(sum(x)),flush=True)

