"""Integer vertex certificate for the 7-smooth prefix, minimum at least 28."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps
from reciprocal_composite_parity import T, E

# Subsets of {3,5,7} use bit values 1,2,4.
order = [1,2,4,3,5,6,7]
R = [0,1025,1043,1240,1012,1240,1240,1240]
Q = [0,818,748,1191,724,1176,1163,1240]

def penalty(coeff):
    return np.array([[coeff[i] if not i&j and order.index(i)>order.index(j)
                      else 0 for j in range(1,8)] for i in range(1,8)],dtype=np.int64)

def proof28():
    a,b,c=caps(28)
    l=tuple(x/4 for x in caps(7)[0])
    e=tuple(x-y for x,y in zip(c,l))
    assert min(e)>=0 and a[0]==b[0]==l[0]==0
    # Later events may charge a marked event only on disjoint odd supports.
    for i in order:
        later=[j for j in order if not j&i and order.index(j)>order.index(i)]
        assert R[i]+sum(R[j]*(a[j]+2*b[j]) for j in later)<=1240
        assert Q[i]+sum(Q[j]*4*l[j] for j in later)+sum(
            R[j]*(a[j]+2*b[j]) for j in order if not i&j)<=1240

        assert sum((R[j]*(a[j]+2*b[j])+Q[j]*4*l[j])
                   for j in order if not i&j)<=1240

    D=lcm(*(x.denominator for x in a+b+c+l+e))
    assert sum(a)+2*sum(b)<1 and 4*sum(l)<1 and sum(c)<1
    assert 50000*D*D<2**63
    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    digits=np.array(list(product(range(3),repeat=7)))
    y=np.array([digits==1,digits==2],dtype=np.int64)*2*ints(b[1:])
    B,C=penalty(R),penalty(Q)
    den=400*D*D
    cut=den*616//1000
    first=second=0
    best=0
    for bits in product(range(2),repeat=7):
        Z=y+ints(a[1:])*bits
        W=100*D-(Z*R[1:])@mask
        base=2*np.sum(Z*(100*D-Z@B),axis=(0,2))
        upper=base+4*(np.maximum(0,W.max(axis=0))*ints(c)).sum(axis=1)
        for idx in np.flatnonzero(upper>cut):
            first+=1
            w=W[[0,1,0,1],idx,:]
            choices=[[j for j in range(4) if w[j,i]>0]+[4] for i in range(1,8)]
            d=np.array(list(product(*choices)))
            second+=len(d)
            Y=np.array([d==j for j in range(4)],dtype=np.int64)*4*ints(l[1:])
            X=w[:,None,:]-(Y*Q[1:])@mask
            val=base[idx]+np.sum(Y*(w[:,None,1:]-Y@C),axis=(0,2))
            val+=4*(np.maximum(0,X.max(axis=0))*ints(e)).sum(axis=1)
            best=max(best,int(val.max()))
            assert val.max()<=cut
    print('D, refined vertices, second vertices, refined max',D,first,second,F(best,den))
    assert first and second

def pure(k,index,L,target):
    a,b,c=caps(k)
    H=max(sum(a[j]+2*b[j] for j in order if not i&j) for i in order)
    assert L*(1+H)<=100*(1+T)
    D=lcm(k,*(x.denominator for x in a+b+c))
    assert a[index]>=F(1,k) and a[0]==b[0]==0
    assert sum(a)+2*sum(b)<1 and sum(c)<1 and 50000*D*D<2**63
    digits=np.array(list(product(range(3),repeat=7)))
    y=np.array([digits==1,digits==2],dtype=np.int64)*[int(2*x*D) for x in b[1:]]
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)
    best=0
    for bits in product(range(2),repeat=7):
        x=[int(t*v*D) for t,v in zip(bits,a[1:])]
        x[index-1]=max(x[index-1],D//k)
        Z=y+x
        U=Z@mask
        val=np.sum(Z*(200*D-L*U[:,:,1:]),axis=(0,2))
        val+=4*(np.maximum(0,100*D-L*U.min(axis=0))*[int(v*D) for v in c]).sum(axis=1)
        best=max(best,int(val.max()))
    v=F(best,400*D*D)
    assert (1-v-E)/T>F(target)
    print(k,v,float((1-v-E)/T))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    pure(25,2,1012,'.034526')
    pure(27,1,1042,'.031633')
    proof28()
