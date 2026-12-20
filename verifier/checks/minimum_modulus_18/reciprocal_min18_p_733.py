"""Raw-row vertex check for P at 7.33. From reciprocal_min18_p_rigidity.py."""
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

def check(fix):
    limit=F(20767,28800)
    cap=833
    a,b,c=caps(18)
    b=list(b)
    b[3]-=F(1,30)
    b=tuple(b)
    l=tuple(x/4 for x in caps(5)[0])
    e=tuple(x-y for x,y in zip(c,l))
    assert min(e)>=0 and a[0]==b[0]==l[0]==0
    R,Q=[0]*8,[0]*8
    for i in reversed(order):
        R[i]=int(cap-sum(R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    for i in reversed(order):
        Q[i]=int(cap-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    assert min(R+Q)>=0
    assert R[3]==R[5]==833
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
    assert 907200%D==0
    D=907200
    assert 50000*D*D<2**63

    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    kink=D//24
    def choices(i):
        h=2*int(b[i]*D)
        if i==3:return [(0,0),(0,h),(h,0),(kink,0),(kink,h-kink)]
        if i in (1,5):
            z=2*D//(18 if i==1 else 42)
            return [(z,0),(h,0),(z,h-z)]
        return [(0,0),(h,0),(0,h)]
    ys=np.array(list(product(*(choices(i) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1)
    rr=R.copy()
    rr[3]=0
    B,C=penalty(R),penalty(Q)
    den=400*D*D
    cut=int(den*limit)
    best=0
    first=second=0
    yp=np.zeros((4,7),dtype=np.int64)
    xp=np.zeros((4,8),dtype=np.int64)
    L=4*ints(l[1:])
    E=4*ints(e)
    for n,i,h in [(20,2,1),(24,1,0)]+list(fix):
        assert D%n==0 and n%4==0 and i==sum(k for k,p in [(1,3),(2,5),(4,7)] if n%p==0)
        if n%8==0:
            E[i]-=4*D//n
            if h>=0:xp[h,i]+=4*D//n
        else:
            L[i-1]-=4*D//n
            if h>=0:yp[h,i-1]+=4*D//n
    assert min(E)>=0 and min(L)>=0
    for bits in product(*[range(3) if i==3 else range(2) for i in range(1,8)]):
        x=ints(a[1:])*bits
        if bits[2]==2:x[2]=kink
        Z=ys+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        base-=4*833*D*(np.maximum(0,ys[0,:,2]-kink)+max(0,x[2]-kink))//14
        X=W[[0,1,0,1],:,:]-((yp*Q[1:])@mask)[:,None,:]
        Y=W[[0,1,0,1],:,1:]-(yp@(C+C.T)+xp@mask.T*Q[1:])[:,None,:]
        base+=(xp[:,None,:]*X).sum(axis=(0,2))+(yp[:,None,:]*(W[[0,1,0,1],:,1:]-(yp@C)[:,None,:])).sum(axis=(0,2))
        upper=base+np.maximum(0,X.max(axis=0))@E+np.maximum(0,Y.max(axis=0))@L
        for idx in np.flatnonzero(upper>cut):
            if upper[idx]<=best:continue
            first+=1
            opts=[[j for j in range(4) if Y[j,idx,i]>0 and L[i]]+[4] for i in range(7)]
            d=np.array(list(product(*opts)))
            second+=len(d)
            y=np.array([d==j for j in range(4)],dtype=np.int64)*L
            w=X[:,idx,None,:]-(y*Q[1:])@mask
            val=base[idx]+np.sum(y*(Y[:,idx,None,:]-y@C),axis=(0,2))+np.maximum(0,w.max(axis=0))@E
            best=max(best,int(val.max()))
    print(first,second,F(max(best,cut),den))
    assert best<=cut and cut==den*limit

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    pre=[(28,4,3),(40,2,1),(56,4,3),(36,1,2),(48,1,0),(72,1,2),(60,3,1),(80,2,1),(96,1,0),(100,2,1)]
    check(pre)
