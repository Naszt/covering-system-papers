"""Sharp seven-smooth prefix for minimum 18. Based on reciprocal_min18_trits.py."""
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

def check(case,drop=0,loss=0):
    cap=995
    a,b,c=caps(18)
    l=tuple(x/4 for x in caps(5)[0])
    e=tuple(x-y for x,y in zip(c,l))
    limit=F(11,15)
    if case=="no24":
        c=tuple(x-F(i==1,24) for i,x in enumerate(c))
        e=tuple(x-y for x,y in zip(c,l))
    if drop:
        limit+=F(995,100*loss)-F(1,drop)
        def remove(seq,i):
            return tuple(x-F(i==j,drop) for j,x in enumerate(seq))
        if drop==45:a=remove(a,3)
        if drop==54:b=remove(b,1)
        if drop in (36,84):
            i=1 if drop==36 else 5
            c,l=remove(c,i),remove(l,i)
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
    D=lcm(D,60480)
    assert D==60480 and a[1]==F(1,18)
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    for i in (1,4):
        assert 995-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not i&j)>=150
    # Fix 18 in parity zero. Remove the even-side capacity of rows known to be outside it.
    def choices(i,t):
        h=2*int(b[i]*D)
        if i==1 and case=="out54":return [(D//9-t,0),(h-D//27,0),(D//9-t,h-D//9),(D//9,h-D//9),(h-D//27,D//27)]
        if i==1:return [(D//9-t,0),(h,0),(D//9-t,h-D//9),(D//9,h-D//9)]
        if (i==3 and case not in ("M","Q","no24","Qhit")) or (i==5 and case in ("Q","both")):
            n=30 if i==3 else 42
            if case=="Q":return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n),(D//36,0),(D//36,h-D//36)]
            return [(0,0),(0,h),(h-2*D//n,0),(h-2*D//n,2*D//n)]
        return [(0,0),(h,0),(0,h)]
    ys=[np.array(list(product(*(choices(i,t) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1) for t in (0,int(D*a[1]))]
    rr=R.copy()
    focus=5 if case=="Q" else (0 if case in ("M","both","no24") else 3)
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
            high=D//(24 if focus==3 else 36)-(D//45 if drop==45 else 0)
            i=focus-1
            if bits[i]==2:x[i]=high
            div=10 if focus==5 else 14
            adj=4*995*D*max(0,x[i]-high)//div
            if case=="same":adj=4*995*D*max(0,x[i]-high)*3//28
        if case=="Qhit":adj=4*995*D**2//120
        Z=ys[bits[0]]+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        if case=="Q":base-=4*995*D*np.maximum(0,ys[bits[0]][0,:,4]-D//36)//10
        base-=adj
        upper=base+4*(np.maximum(0,W.max(axis=0))*ints(c)).sum(axis=1)
        for idx in np.flatnonzero(upper>cut):
            first+=1
            w=W[[0,1,0,1],idx,:]
            opts=[[j for j in range(4) if w[j,i]>0]+[4] for i in range(1,8)]
            i={"out36":1,"out84":5}.get(case)

            d=np.array(list(product(*opts)))
            second+=len(d)*(3 if i else 1)
            Y=np.array([d==j for j in range(4)],dtype=np.int64)*4*ints(l[1:])
            if i:
                Y[:,:,i-1]=np.array([d[:,i-1]==j for j in range(4)])*(4*int(l[i]*D)-4*D//(36 if i==1 else 84))
                Z2=np.repeat(Y,3,axis=1)
                for j in (1,3):Z2[j,j//2::3,i-1]+=4*D//(36 if i==1 else 84)
                Y=Z2
            X=w[:,None,:]-(Y*Q[1:])@mask
            val=base[idx]+np.sum(Y*(w[:,None,1:]-Y@C),axis=(0,2))
            v=np.maximum(0,X.max(axis=0))
            val+=4*(v*ints(e)).sum(axis=1)
            if case=="M":
                # 24 forced odd, 32 and 56 optional. Only charge when all use one mod-4 class.
                loss0=np.full(len(d),den,dtype=np.int64)
                for j in (1,3):
                    q24=(4*D//24)*(v[:,1]-X[j,:,1])
                    q32=(4*D//32)*(v[:,0]-np.maximum(0,np.delete(X[:,:,0],j,axis=0).max(axis=0)))
                    q56=(4*D//56)*(v[:,4]-np.maximum(0,np.delete(X[:,:,4],j,axis=0).max(axis=0)))
                    loss0=np.minimum(loss0,q24+np.minimum(np.minimum(q32,q56),4*D**2*150//224))
                val-=loss0
            best=max(best,int(val.max()))
    print(case,drop,first,second,limit,flush=True)
    assert best<=cut

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for tag in ['no24','M','Q','Qhit','both','same','out36','out54','out84']:check(tag)
    for n,k in [(45,630),(54,378),(36,252),(84,252)]:check('delete',n,k)
    # The two earlier trit cases use the original order.
    from reciprocal_min18_trits import check as trits
    trits(0,0,F(705,1000))
    trits(1,0,F(713,1000))
    assert F(20287,28800)+F(1,18)-F(995,12600)<F(11,15)
    from reciprocal_min18_mod30_v3 import lower
    assert lower(F(11,15))>F('.02788067')
    print('lower',lower(F(11,15)))
