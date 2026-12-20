"""Conditional bound for minimum 18, adapted from reciprocal_min18_sharp.py."""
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

def check(case):
    cap=666
    a,b,c=caps(18)
    l=tuple(x/4 for x in caps(5)[0])
    e=tuple(x-y for x,y in zip(c,l))
    limit=F(7552,10000)
    assert min(e)>=0 and a[0]==b[0]==l[0]==0
    R,Q=[0]*8,[0]*8
    for i in reversed(order):
        R[i]=int(cap-sum(R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    for i in reversed(order):
        Q[i]=int(cap-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    assert min(R+Q)>=0
    assert R[3]==R[5]==666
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
    D=lcm(D,60480)
    assert D==60480 and a[1]==F(1,18)
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    for i in (1,4):
        assert 666-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not i&j)>=90
    # Fix 18 in parity zero. Remove the even-side capacity of rows known to be outside it.
    def choices(i,t):
        h=2*int(b[i]*D)
        if i==1:return [(D//9-t,0),(h,0),(D//9-t,h-D//9),(D//9,h-D//9)]
        if (i==3 and case in ("P","both","m30")) or (i==5 and case in ("Q","both","m42")):
            n=30 if i==3 else 42
            if case=="Q":return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n),(D//36,0),(D//36,h-D//36)]
            return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n)]
        return [(0,0),(h,0),(0,h)]
    ys=[np.array(list(product(*(choices(i,t) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1) for t in (0,int(D*a[1]))]
    rr=R.copy()
    if case=="m3":rr[3]=200
    if case=="m5":rr[5]=200
    if case=="Qhit":rr[3]=0
    if case=="d5":rr[5]=0
    focus={"Q":5,"P":3,"d3":3}.get(case,0)
    if focus:rr[focus]=0
    B,C=penalty(R),penalty(Q)
    den=400*D*D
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
            adj=4*666*D*max(0,x[i]-high)//div
        if case in ("m3","m5"):adj=4*(666-200)*D*D//(240 if case=="m3" else 336)
        if case in ("d3","d5"):adj+=4*666*D*D//(210 if case=="d3" else 168)
        if case=="Qhit":adj=4*666*D*D//120
        Z=ys[bits[0]]+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        if case=="Q":base-=4*666*D*np.maximum(0,ys[bits[0]][0,:,4]-D//36)//10
        base-=adj
        upper=base+4*(np.maximum(0,W.max(axis=0))*ints(c)).sum(axis=1)
        for idx in np.flatnonzero(upper>cut):
            if upper[idx]<=best:continue
            first+=1
            w=W[[0,1,0,1],idx,:]
            opts=[[j for j in range(4) if w[j,i]>0]+[4] for i in range(1,8)]
            d=np.array(list(product(*opts)))
            second+=len(d)
            Y=np.array([d==j for j in range(4)],dtype=np.int64)*4*ints(l[1:])
            X=w[:,None,:]-(Y*Q[1:])@mask
            val=base[idx]+np.sum(Y*(w[:,None,1:]-Y@C),axis=(0,2))
            v=np.maximum(0,X.max(axis=0))
            val+=4*(v*ints(e)).sum(axis=1)
            if case.startswith("m"):
                # 24 forced odd, 32 and 56 optional. Only charge when all use one mod-4 class.
                loss0=np.full(len(d),den,dtype=np.int64)
                for j in (1,3):
                    q24=(4*D//24)*(v[:,1]-X[j,:,1])
                    q32=(4*D//32)*(v[:,0]-np.maximum(0,np.delete(X[:,:,0],j,axis=0).max(axis=0)))
                    q56=(4*D//56)*(v[:,4]-np.maximum(0,np.delete(X[:,:,4],j,axis=0).max(axis=0)))
                    loss0=np.minimum(loss0,q24+np.minimum(np.minimum(q32,q56),4*D**2*90//224))
                val-=loss0
                if case=="mout":val-=4*(D//48)*(v[:,1]-np.maximum(0,X[1::2,:,1].max(axis=0)))
            best=max(best,int(val.max()))
    print(case,first,second,F(max(best,cut),den),flush=True)
    assert best<=cut

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for tag in ("both","P","Q","Qhit","d3","d5","m30","m42","m3","m5","mout"):check(tag)
