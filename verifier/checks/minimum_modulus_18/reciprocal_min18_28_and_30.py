"""Restrictions on 28 and the overlap of 30. Adapted from reciprocal_min18_p_733.py."""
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

def check(fix,cap,limit,omit=0,odd54=False):
    a,b,c=caps(18)
    a=list(a)
    b=list(b)
    if omit==45:a[3]-=F(1,45)
    if omit==54:b[1]-=F(1,54)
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
    assert R[3]==R[5]==cap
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
        if i==3:
            z=2*D//30
            return [(0,z),(0,h),(h-z,z),(kink,z),(kink,h-kink)]
        if i in (1,5):
            z=2*D//(18 if i==1 else 42)
            if i==1 and odd54:return [(z,2*D//54),(h-2*D//54,2*D//54),(z,h-z)]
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
        if bits[2]==2:x[2]=kink-D//45*(omit==45)
        Z=ys+x
        W=100*D-(Z*np.array([rr[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-np.stack([Z[0]@penalty(rr),Z[1]@B])),axis=(0,2))
        base-=4*cap*D*(np.maximum(0,ys[0,:,2]-kink)+max(0,x[2]-kink+D//45*(omit==45)))//14
        # In h=2 a 28 row marks at least 1/28 of the remaining z3 mass.
        if (28,4,2) in fix:
            assert omit!=45 or kink-D//45>=0
            base-=4*cap*D*(np.minimum(ys[0,:,2],kink)+min(x[2],kink-D//45*(omit==45)))//28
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
    print(fix[-1],cap,omit,odd54,first,second,F(max(best,cut),den),flush=True)
    assert cut==den*limit and best<=cut


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    from reciprocal_min18_with20_prune import prices,eval_fee,TAIL_ERR,B_EXCESS,beta
    fx=[(28,4,3)]
    lim=F('.7059')
    from reciprocal_min18_need36 import check_branch
    assert F(11,15)+F(1,28)-F('9.95')*(F(1,252)+F(1,420))<lim
    assert F(11,15)+F(1,28)-F('9.95')*(F(1,168)+F(1,252))<lim
    assert F(2,597)*F('9.95')==F(1,30)
    for h in (2,3):
        check_branch(995,'42_30out_miss42',lim,fix_extra=[(28,4,h)])
    even=[(28,4,2),(36,1,0)]
    check([(28,4,2),(36,1,-1)],995,lim)
    for m in (45,54):check(even,995,lim,omit=m)
    check(even,995,lim,odd54=True)
    for m in (45,54):check(fx,995,lim,omit=m)
    check(fx,995,lim,odd54=True)
    for n,i in ((36,1),(40,2),(48,1)):
        check(fx+[(n,i,-1)],995,lim)
    for h in (0,2,3):check(fx+[(40,2,h)],995,lim)
    for h in (1,3):check(fx+[(48,1,h)],995,lim)
    v=F(80781,112000)
    check(fx,833,v)
    rows=[(18,0,0),(20,1,0),(24,0,1),(28,3,0),(30,1,0),(36,2,1),
          (40,1,0),(42,0,2),(45,0,6),(48,4,1),(54,0,3)]
    fee=eval_fee(prices(),rows,overlap_pairs=[(28,30,420),(28,45,1260)],max_2pow={40:4},max_3pow={30:1})
    print('fee',float(fee),'bound',float(1+((1-beta)*(1-v)-fee-TAIL_ERR)/beta))
    assert fee<F('.004026')
    assert (1-beta)*(1-v)-F('.004026')-TAIL_ERR>beta*B_EXCESS
