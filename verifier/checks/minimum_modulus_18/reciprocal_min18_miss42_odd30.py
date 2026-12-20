"""Missing 42 and odd 30. Adapted from reciprocal_min18_p_733.py."""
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

def check(fix,cap,limit,missing=(),odd=(),even=()):
    a,b,c=caps(18)
    a=list(a)
    b=list(b)
    b[5]-=F(1,42)
    def typ(n):return sum(i for i,p in [(1,3),(2,5),(4,7)] if n%p==0)
    for omit in missing:
        if omit%4:(b if omit%2==0 else a)[typ(omit)]-=F(1,omit)
        elif omit:fix=fix+[(omit,typ(omit),-1)]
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
    D=lcm(D,907200,*missing,*odd,*even)
    assert 50000*D*D<2**63

    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)

    def choices(i):
        h=2*int(b[i]*D)
        lo=sum(2*D//m for m in (18,)+even if typ(m)==i)
        hi=sum(2*D//m for m in (30,)+odd if typ(m)==i)
        assert lo+hi<=h
        return [(lo,hi),(lo,h-lo),(h-hi,hi)]
    ys=np.array(list(product(*(choices(i) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1)


    B,C=penalty(R),penalty(Q)
    den=400*D*D
    cut=int(den*limit)
    assert cut==den*limit
    best=0

    yp=np.zeros((4,7),dtype=np.int64)
    xp=np.zeros((4,8),dtype=np.int64)
    L=4*ints(l[1:])
    E=4*ints(e)
    for n,i,h in [(20,2,1),(24,1,0),(28,4,-1)]+list(fix):
        assert D%n==0 and n%4==0 and i==sum(k for k,p in [(1,3),(2,5),(4,7)] if n%p==0)
        if n%8==0:
            E[i]-=4*D//n
            if h>=0:xp[h,i]+=4*D//n
        else:
            L[i-1]-=4*D//n
            if h>=0:yp[h,i-1]+=4*D//n
    assert min(E)>=0 and min(L)>=0
    for bits in product(*[range(2) for i in range(1,8)]):
        x=ints(a[1:])*bits
        Z=ys+x
        W=100*D-(Z*np.array([R[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-Z@B),axis=(0,2))
        X=W[[0,1,0,1],:,:]-((yp*Q[1:])@mask)[:,None,:]
        Y=W[[0,1,0,1],:,1:]-(yp@(C+C.T)+xp@mask.T*Q[1:])[:,None,:]
        base+=(xp[:,None,:]*X).sum(axis=(0,2))+(yp[:,None,:]*(W[[0,1,0,1],:,1:]-(yp@C)[:,None,:])).sum(axis=(0,2))
        upper=base+np.maximum(0,X.max(axis=0))@E+np.maximum(0,Y.max(axis=0))@L
        for idx in np.flatnonzero(upper>cut):
            if upper[idx]<=best:continue

            opts=[[j for j in range(4) if Y[j,idx,i]>0 and L[i]]+[4] for i in range(7)]
            d=np.array(list(product(*opts)))

            y=np.array([d==j for j in range(4)],dtype=np.int64)*L
            w=X[:,idx,None,:]-(y*Q[1:])@mask
            val=base[idx]+np.sum(y*(Y[:,idx,None,:]-y@C),axis=(0,2))+np.maximum(0,w.max(axis=0))@E
            best=max(best,int(val.max()))
    return F(max(best,cut),den)

T=F('.7059')
def verify(missing=(),fixed=(),odd=(),bound=T):
    fix=[(m,5 if m in (84,168) else 1,h) for m,h in fixed]
    r=check(fix,995,bound,missing,odd)
    assert r<=bound,(missing,fixed,odd,r,float(r))

def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for m in (36,40,45,48):
        verify((m,))
    # A row in the second column can be restored after the indicated deletion.
    for n,limit,required,evens,L in [
        (50,'.695',(84,126,162),(84,126,162),4050),
        (54,'.695',(84,126,162),(84,126,162),4050),
        (48,'.6951',(54,84,126),(54,84,126),3150),
        (60,'.6962',(54,72,84,126),(54,72,84,126),2100),
        (70,'.69858',(54,72,84,126),(54,72,126),1350)]:
        fixed=((48,3),) if n==48 else ()
        miss=() if fixed else (n,)
        verify(miss+(75,),fixed,bound=F(limit))
        assert F(limit)+F(1,75)-F(995,100*L)<T
        for m in required:
            verify(miss+(m,),fixed)
        for m in evens:
            if m%4:
                verify(miss,fixed,(m,))
            else:
                for h in (1,3):
                    verify(miss,fixed+((m,h),))
        print('Verified',n,flush=True)
    verify((70,84))
    verify((70,168),((84,3),))
    verify((70,),((84,1),))
    verify((70,),((168,1),))
    verify((70,),((84,3),(168,3)))
    verify((70,168),bound=F('.70596'))
    assert F('.70596')+F(1,168)-F(995,100*504)<T
    for miss,fix,q,L in [
        ((70,75),((84,3),),'.69336',4200),
        ((70,75),((168,3),),'.69597',2100),
        ((70,75,168),(),'.69262',2100)]:
        verify(miss,fix,bound=F(q))
        assert F(q)+F(1,75)-F(995,100*L)<T
    for hits in (F(1,1800)+F(1,3150)-F(1,lcm(75,72,126)),
                 F(1,2100)+F(1,4200)):
        assert F('.69858')+F(1,75)-F(995,100)*hits<T
    print('All checks passed')

if __name__=='__main__':
    main()
