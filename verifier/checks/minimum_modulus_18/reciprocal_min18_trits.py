"""Refine reciprocal_min18_prefix.py using collisions in the three residues mod 3.
Cases 24,42,30: the specified row (48 instead of 24 if missing=24) is
absent from the parity of 18. Cases 0,1: a clash with 42 or 30 respectively.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps

# Subsets of {3,5,7} use bit values 1,2,4.
order = [1,2,4,3,5,6,7]
def penalty(coeff):
    return np.array([[coeff[i] if not i&j and order.index(i)>order.index(j)
                      else 0 for j in range(1,8)] for i in range(1,8)],dtype=np.int64)

def check(case,missing,limit):
    cap=995
    m=48 if missing==24 else 24
    k=18
    a,b,c=caps(k)
    l=tuple(x/4 for x in caps(5)[0])
    if missing==24:c=tuple(x-F(i==1,24) for i,x in enumerate(c))
    if missing==30:b=tuple(x-F(i==3,30) for i,x in enumerate(b))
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
    assert D==20160 and a[1]==F(1,18) and a[3]==F(7,120)
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    # Fix 18 in parity zero. In cases 30 or 42 the indicated row cannot lie there.
    def choices(i,t):
        h=2*int(b[i]*D)
        if i==1:return [(D//9-t,0),(h,0),(D//9-t,h-D//9),(D//9,h-D//9)]
        if (i,case) in [(3,30),(5,42)]:
            return [(0,0),(0,h),(h-2*D//case,0),(h-2*D//case,2*D//case)]
        return [(0,0),(h,0),(0,h)]
    ys=[np.array(list(product(*(choices(i,t) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1) for t in (0,int(D*a[1]))]
    rr=R.copy()
    if case==0:rr[5]=0
    if case in (30,1):rr[3]=0
    B,C=penalty(R),penalty(Q)
    den=400*D*D
    cut=int(den*limit)
    first=second=0
    best=0
    for bits in product(*[range(3) if i==3 and case==30 else range(2) for i in range(1,8)]):
        x=ints(a[1:])*bits
        if case==30 and bits[2]>0:x[2]=D//24 if bits[2]==2 else int(D*a[3])
        Z=ys[bits[0]]+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        adjustment=0 if case else 4*995*D**2//lcm(42,m)
        if case==30:adjustment=4*995*D*max(0,x[2]-D//24)//max(14,m//3)
        if case==1:adjustment=4*995*D**2//max(210,lcm(30,m))
        base-=adjustment
        upper=base+4*(np.maximum(0,W.max(axis=0))*ints(c)).sum(axis=1)
        for idx in np.flatnonzero(upper>cut):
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
            if case==24:val-=4*(D//m)*(v[:,1]-np.maximum(0,X[1::2,:,1].max(axis=0)))
            best=max(best,int(val.max()))
    print(missing,case,first,second,F(max(best,cut),den),flush=True)
    assert best<=cut

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    target=F(705,1000)
    for case in [0,1,24,42,30]:
        check(case,0,{0:target,1:F(713,1000),24:F(11321,15360),
                      42:F(148409,201600),30:F(12401,16800)}[case])
        check(case,24,target)
    for case in (24,42):check(case,30,target)
    # Certified lower line in reciprocal_min18_tail.py
    def lower(v):
        return F('.02490777')+F('.1116294')*(F(21887,28800)-v)
    assert lower(F(12401,16800))>F('.02734246')
    assert lower(target)>F('.030933078776')
    print(float(lower(target)),float(lower(F(12401,16800))))
