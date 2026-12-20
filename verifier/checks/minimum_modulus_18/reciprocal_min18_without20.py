"""Bound without modulus 20, adapted from reciprocal_min18_balance.py."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps

# Subsets of {3,5,7} use bit values 1,2,4.
order = [1,4,2,3,5,6,7]
def penalty(coeff):
    return np.array([[coeff[i] if not i&j and order.index(i)>order.index(j)
                      else 0 for j in range(1,8)] for i in range(1,8)],dtype=np.int64)

def check(case,remove=0,mode="free"):
    cap=995
    a,b,c=caps(18)
    a=list(a)
    if remove==30:
        b=list(b);b[3]-=F(1,30);b=tuple(b)
    elif remove:a[{21:5,75:3,27:1}[remove]]-=F(1,remove)
    a=tuple(a)
    l=tuple(x/4 for x in caps(5)[0])
    e=tuple(x-y for x,y in zip(c,l))
    limit=F(7059,10000)- (F(1,27)-F(995,27000) if remove==27 else 0)
    assert min(e)>=0 and a[0]==b[0]==l[0]==0
    R,Q=[0]*8,[0]*8
    for i in reversed(order):
        R[i]=int(cap-sum(R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    for i in reversed(order):
        Q[i]=int(cap-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    assert min(R+Q)>=0
    assert R[3]==R[5]==995
    # Later events may charge a marked event only on disjoint odd supports.
    for i in order:
        later=[j for j in order if not j&i and order.index(j)>order.index(i)]
        assert R[i]+sum(R[j]*(a[j]+2*b[j]) for j in later)<=cap
        assert Q[i]+sum(Q[j]*4*l[j] for j in later)+sum(
            R[j]*(a[j]+2*b[j]) for j in order if not i&j)<=cap

        assert sum((R[j]*(a[j]+2*b[j])+Q[j]*4*l[j])
                   for j in order if not i&j)<=cap

    D=lcm(*(x.denominator for x in a+b+c+l+e))
    assert sum(a)+2*sum(b)<1 and 4*sum(l)<1 and sum(c)<1
    D=lcm(D,302400)
    assert D==302400 and l[2]==F(1,16)
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    # Fix 18 in parity zero. Remove the even-side capacity of rows known to be outside it.
    def choices(i):
        h=2*int(b[i]*D)
        if i==1:return [(D//9,0),(h,0),(D//9,h-D//9)]
        if (i==3 and (case in ("P","both") or mode=="out30")) or (i==5 and (case in ("Q","both") or mode=="out42")):
            n=30 if i==3 else 42
            if case=="Q":return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n),(D//36,0),(D//36,h-D//36)]
            return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n)]
        return [(0,0),(h,0),(0,h)]
    ys=np.array(list(product(*(choices(i) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1)
    rr=R.copy()
    if case=="Qhit":rr[3]=0
    if case=="d5":rr[5]=0
    focus={"Q":5,"P":3,"d3":3}.get(case,0)
    if focus:rr[focus]=0
    B,C=penalty(R),penalty(Q)
    den=400*D*D
    restore=F(1,48)-F(995,120000)
    assert den*restore==den*1505//120000 and (den*limit).denominator==1
    cut=int(den*limit)
    first=second=0
    best=0
    for bits in product(*[range(3) if i==focus else range(2) for i in range(1,8)]):
        x=ints(a[1:])*bits
        adj=0
        if focus:
            high=D//(24 if focus==3 else 36)
            i=focus-1
            if bits[i]==2:x[i]=high
            div=10 if focus==5 else 14
            adj=4*995*D*max(0,x[i]-high)//div
        if case in ("d3","d5"):adj+=4*995*D*D//(210 if case=="d3" else 168)
        if case=="Qhit":adj=4*995*D*D//120
        Z=ys+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        if case=="Q":base-=4*995*D*np.maximum(0,ys[0,:,4]-D//36)//10
        base-=adj
        upper=base+4*(np.maximum(0,W.max(axis=0))*ints(c)).sum(axis=1)
        upper-=4*(D//20)*(np.maximum(0,W[:,:,2].max(axis=0)))
        upper-=4*(D//24)*(np.maximum(0,W[:,:,1].max(axis=0))-(0 if case=="no24" else W[int(case=="M"),:,1]))
        # A deleted 48 can be restored with a positive allowance.
        if mode=="drop48":upper+=den*1505//120000
        for idx in np.flatnonzero(upper>cut):
            if upper[idx]<=best:continue
            first+=1
            w=W[[0,1,0,1],idx,:]
            opts=[[j for j in range(4) if w[j,i]>0]+[4] for i in range(1,8)]
            d=np.array(list(product(*opts)))
            second+=len(d)
            Y=np.array([d==j for j in range(4)],dtype=np.int64)*4*ints(l[1:])
            Y[:,:,1]//=5
            X=w[:,None,:]-(Y*Q[1:])@mask
            val=base[idx]+np.sum(Y*(w[:,None,1:]-Y@C),axis=(0,2))
            v=np.maximum(0,X.max(axis=0))
            val+=4*(v*ints(e)).sum(axis=1)
            val-=4*(D//24)*(v[:,1]-(0 if case=="no24" else X[3 if case=="M" else 0,:,1]))
            if case=="M":
                other=lambda n,i:4*(D//n)*(v[:,i]-np.maximum(0,X[:3,:,i].max(axis=0)))
                q32,q40=other(32,0),other(40,2)
                odd48=4*(D//48)*(v[:,1]-np.maximum(0,X[1::2,:,1].max(axis=0)))
                if mode=="drop48":
                    val-=4*(D//48)*v[:,1]-den*1505//120000
                if mode=="split":
                    q48=4*(D//48)*(v[:,1]-np.maximum(0,X[1,:,1]))
                    val-=np.minimum(q40+odd48,q32+q48)
                else:
                    val-=np.minimum(q32,q40)
                    if mode=="odd48":val-=odd48
            best=max(best,int(val.max()))
    print(case,remove,mode,first,second,F(max(best,cut),den),flush=True)
    assert best<=cut

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    assert F("0.02490777")+F("0.1116294")*(F(21887,28800)-F(".7059"))>F(".03094304")
    check("no24")
    for tag in ("Q","Qhit","d3","d5"):check(tag)
    check("both",21)
    check("both",75)
    check("P",21)
    check("P",75)
    for n in (21,30):check("M",n)
    for n in (75,27):
        for mode in ("out30","out42"):check("M",n,mode)
    check("M",75,"odd48")
    check("M",27,"drop48")
    check("M",27,"split")
