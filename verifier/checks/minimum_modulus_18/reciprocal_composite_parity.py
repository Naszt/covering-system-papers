"""Parity bound using the support of the later member of an overlap."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps

T=F('13.11381')
E=F('.00002413')

def parity(k,n=None):
    a,b,c=caps(k)
    if n is not None:
        assert n>=k
        v=n
        for p in (2,3,5,7):
            while v%p==0:v//=p
        assert v==1
        col=int(n%2==0)+int(n%4==0)
        idx=sum(1<<i for i,p in enumerate((3,5,7)) if n%p==0)
        abc=list(map(list,(a,b,c)))
        abc[col][idx]-=F(1,n)
        a,b,c=map(tuple,abc)
    H=max(sum(a[j]+2*b[j] for j in range(1,8) if j&i==0) for i in range(1,8))
    L=int((T+1)*100/(1+H))
    assert F(L,100)*(1+H)<=T+1
    d=lcm(*(v.denominator for v in a+b+c))
    bound=sum(a)+2*sum(b)
    assert bound<2 and sum(c)<1 and L<=1500
    assert 40000*d*d<2**63
    assert a[0]==b[0]==0
    digits=np.array(list(product(range(3),repeat=7)),dtype=np.int64)
    y=np.array([digits==1,digits==2],dtype=np.int64)*[int(2*x*d) for x in b[1:]]
    mat=np.array([[not i&j for j in range(8)] for i in range(1,8)],dtype=np.int64)
    C=np.array([int(x*d) for x in c],dtype=np.int64)
    best=0
    for bits in product(range(2),repeat=7):
        z=y+[int(t*x*d) for t,x in zip(bits,a[1:])]
        u=z@mat
        val=(z*(200*d-L*u[:,:,1:])).sum(axis=(0,2))
        val+=4*(C*np.maximum(0,100*d-L*u.min(axis=0))).sum(axis=1)
        best=max(best,int(val.max()))
    v=F(best,400*d*d)
    r=(1-v-E)/T
    print(k,n,H,L,v,float(r))
    return r

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for k in (12,14,15,16,18,20,21,24,25,27,28,30,31):
        parity(k)
    for n in (36,40,42,48,54,60,72,84,90,96,108):
        assert parity(30,n)>F('.03096')
