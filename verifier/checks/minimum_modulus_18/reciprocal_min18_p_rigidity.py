"""No 30, branch P. Raw-row budget from reciprocal_min18_without20.py."""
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

def check(fix=(),omit=0,force=0,q63=False,q50=False,odd90=False,limit=F(7059,10000)):
    assert omit in (0,45,54,70,90) and force in (0,21,81,75,45)
    cap=995
    a,b,c=caps(18)
    b=list(b)
    b[3]-=F(1,30)
    a=list(a)
    # force=45 means a 45 row in the trit of 42, force=75 means present.
    assert not (omit==45 and force==45)
    if omit:
        i=sum(k for k,p in [(1,3),(2,5),(4,7)] if omit%p==0)
        (b if omit%2==0 else a)[i]-=F(1,omit)
    a=tuple(a)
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
    D=lcm(D,907200)
    assert D==907200 and a[1]==F(1,18)
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    kink=D//24-2*D//90*(omit==90)
    def choices(i):
        h=2*int(b[i]*D)
        if i==3 and odd90:
            l0=2*D//90
            return [(0,l0),(0,h),(h-l0,l0)]
        if q50 and i==2:
            u=2*D//50
            return [(0,u),(0,h),(h-u,u)]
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
        if bits[2]==2:x[2]=D//24-(D//45 if omit==45 else 0)+(D//75 if force==75 else 0)
        if force:
            i=sum(k for k,p in [(1,3),(2,5),(4,7)] if force%p==0)
            if x[i-1]==0:x[i-1]=D//force
        if q63 and x[4]==0:x[4]=D//63
        Z=ys+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        base-=4*995*D*(np.maximum(0,ys[0,:,2]-kink)+max(D//force if force in (75,45) else 0,x[2]-D//24+(D//45 if force==45 or omit==45 else 0)))//14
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
    print(fix[-1:],omit,force,q63,q50,odd90,first,second,F(max(best,cut),den),flush=True)
    assert best<=cut


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    check(limit=F(4121,5760))
    for n,i,h in [(28,4,3),(40,2,1),(56,4,3)]:
        for j in range(-1,4):
            if h!=j:check([(n,i,j)])
    pre=[(28,4,3),(40,2,1),(56,4,3)]
    for n,i in [(36,1),(48,1),(60,3),(72,1),(80,2),(84,5),(96,1),(100,2)]:
        check(pre+[(n,i,-1)])
    for n in (54,70,90):check(pre,omit=n)
    check(pre,odd90=True)
    for n in (21,81):check(pre,force=n)
    check(pre,force=45)
    check(pre,force=75,limit=F(237973,336000))
    check(pre,q50=True,q63=True)
    check(pre,q50=True,force=75)
    check(pre,q63=True,force=75)
    check(pre,omit=45,q50=True)
    check(pre,omit=45,force=75)
    assert F(237973,336000)-F(995,210000)<F(".7059")
