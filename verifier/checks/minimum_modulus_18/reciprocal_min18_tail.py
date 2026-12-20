"""Minimum 18 and 19+. Refines reciprocal_min21_tail.py by missing prime supports."""
from fractions import Fraction as F
from math import prod, isqrt, factorial
from bisect import bisect_left
from itertools import product
from collections import defaultdict


plans=[(int(x),g,o) for x,g,o in map(str.split,"""17972040 11111222 01234567
940671 10112222 10234567
2580012 10121222 10234567
7397033 01122212 01234657
9227681 01122122 01234567
17319536 11011222 20134567
25614400 11102222 30124567
6676093 11112122 01234567
10392585 10121222 10243567
1096738 01121212 01234657
783211 10121222 01243567""".splitlines())]
beta=F('.891189')
A=F(35,8)
S=10**22
K=4000
powers=[S]
for i in range(K):
    powers.append((powers[-1]*4001+3999)//4000)
low=[S]
for i in range(K):
    low.append(low[-1]*4001//4000)

def up(a,b):
    return (a+b-1)//b

def early():
    ps=[11,13,17,19,23,29,31,37]
    assert sum(t for t,_,_ in plans)==10**8
    C,D,V,L=[[F(0)]*256 for _ in range(4)]
    ratio=1
    for t,gg,oo in plans:
        g=list(map(int,gg))
        order=list(map(int,oo))
        assert sorted(order)==list(range(8)) and len(g)==8 and min(g)>=0 and max(g)<=7 and t>0
        w=[F(p-1,p-1-h) for p,h in zip(ps,g)]
        ratio=max(ratio,prod(1+(y-1)*F(3*p-1,(p-1)**2) for y,p in zip(w,ps)))
        theta=F(t,10**8)
        for J in range(256):
            z=theta
            l=theta
            for i in order:
                p,h,y=ps[i],g[i],w[i]
                if J>>i&1:
                    z*=y
                    cut=l*y
                    l*=y*F(p-1,p)
                    H=sum(F(1,j) for j in range(1,h+1))
                    c=z-cut*H/A
                    d=z-cut*min(h,1)
                else:
                    l*=1-y/p
            V[J]+=z
            L[J]+=l
            if J:
                C[J]+=c
                D[J]+=d
    dist=[0]*(K+1)
    fee=err=0
    moment=0
    support=[]
    for J in range(256):
        mass=A/prod(p-1 for i,p in enumerate(ps) if J>>i&1)
        if J:
            e=C[J]-beta
            assert D[J]>=0
            fee+=mass*(max(0,e)+max(0,e-D[J]/A))
            err+=mass*max(0,e-F(3,2)*D[J]/A)
        support.append((J.bit_count(),up(mass.numerator*S,mass.denominator),
                        up(S*V[J].numerator,V[J].denominator),int(S*L[J])))
        moment+=up(mass.numerator*V[J].numerator**40*S,mass.denominator*V[J].denominator**40)
    dist[0]=S
    print('early',float(fee),float(err),float(ratio),flush=True)
    return support,dist,S,up(S*ratio.numerator,ratio.denominator),moment,fee,err

import numpy as np
D=10**12
def tables(g,m,top):
 assert 0<g<=m<=110000
 P=(2,3,5,7)
 Q=(11,13,17,19,23,29,31,37)
 j=np.arange(g+1,m+1,dtype=np.int64)
 x=np.arange(m+1,dtype=np.int64)
 def power(p):
    a=np.full_like(j,p)
    while (j%a==0).any():a[j%a==0]*=p
    return a
 pp=[power(p) for p in P]
 # Count i <= t with no Q prime except each specified one
 ok=np.zeros(m+1,dtype=np.int64)
 for q in Q:ok[::q]+=1
 count=[np.cumsum(((ok==1)&(x%q==0)).astype(np.int64)) for q in Q]
 res=[]
 for vv in product(*(range(t+1) for t in top)):
    weight=prod(F(1,p**i)*(F(p-1,p) if i<t else 1) for p,i,t in zip(P,vv,top))
    assert m<=110000 and m*prod(p**t for p,t in zip(P,top))<2**60
    factors=[1]
    for p,i,t,v in zip(P,vv,top,pp):
        if i<t:factors+=[-x*v*p**i for x in factors]
    rank=np.zeros_like(j)
    saves=np.zeros((8,len(j)),dtype=np.int64)
    for a in factors:
        idx=(j-1)//abs(a)
        sign=1 if np.all(a>0) else -1
        rank+=sign*idx
        for k in range(8):saves[k]+=sign*count[k][idx]
    for k,q in enumerate(Q):saves[k,j%q==0]=0
    saves.sort(axis=0)
    assert np.all(saves>=0)
    h=[];s=np.zeros_like(j)
    for k in range(9):
        h.append(int((D//j[rank-s<g]).sum()))
        if k<8:s+=saves[k]
    res.append((h[::-1],weight))
 base=sum(D//i for i in range(1,g+1))
 assert sum(w for h,w in res)==1
 out=[]
 for k in range(9):
    table=defaultdict(F)
    for h,w in res:table[base+h[k]]+=w
    out.append([(h,up(w.numerator*S,w.denominator)) for h,w in table.items()])
 return out

def main():
    support,dist,disc,ratio,moment,fee,err=early()
    flags=bytearray([1])*(10**7+1)
    for i in range(2,isqrt(len(flags))+1):
        if flags[i]:flags[i*i::i]=bytes((len(flags)-1-i*i)//i+1)
    assert sum(flags[2:])==664579
    from reciprocal_prime_blocks import check as check_uniform_tail
    check_uniform_tail()
    total=F(0)
    prev=37
    ends=[47,61,79,101,131,167,227,317,431,631,937,1409,2203,3500,5500,9000,16000,30000,60000,120000,250000,500000,1000000,2000000,4000000,7000000,10**7]
    quotas=[3,4,5,6,7,8,9,11,14,18,24,33,46,68,96,135,210,350,600,1100,2100,3800,7000,13000,23000,40000,55000]
    assert len(ends)==len(quotas) and ends[-1]==10**7
    for H,g in zip(ends,quotas):
        hist=tables(g,min(prev,max(110,2*g)),(4,3,2,2) if g<=600 else (2,2,1,1))
        start=total
        left=prev
        for l in range(1,13):
            end=prev+(H-prev)*l//12
            bins=defaultdict(int)
            for p in range(left+1,end+1):
                if not flags[p]:continue
                a=p-1
                assert 0<g<a
                disc=disc*(p*(a-g)-a)//(p*(a-g))
                ratio=up(ratio*((a-g)*a*a+g*(3*p-1)),(a-g)*a*a)
                k=bisect_left(low,up(a*S,a-g))
                assert 0<k<=K
                bins[k]+=up(S,a)
                moment=up(moment*(a*S**40+power40[k]),a*S**40)
            left=end
            if not bins:continue
            # exp(sum b_i t^i) times previous distribution, constant part removed
            delta=[0]*(K+1)
            for k,b in bins.items():
                for i in range(k,K+1):
                    delta[i]+=up(b*dist[i-k],S)
            term=delta.copy()
            for j in range(2,15):
                nxt=[0]*(K+1)
                for k,b in bins.items():
                    # Earlier factors can occupy smaller bins than k.
                    for i in range(k+(j-1)*min(bins),K+1):
                        nxt[i]+=up(b*term[i-k],S*j)
                for i,v in enumerate(nxt):delta[i]+=v
                term=nxt
            assert 10*sum(bins.values())<=S
            # sum of omitted coefficients, unweighted, < 2*0.1^15/15! times sum(dist)
            assert sum(dist)<50*S and 100*S < 10**15*factorial(15)
            delta=[v+1 for v in delta]
            P=[0]*(K+2);Q=[0]*(K+2)
            for i in range(K,-1,-1):
                dist[i]+=delta[i]
                P[i]=P[i+1]+delta[i]
                Q[i]=Q[i+1]+delta[i]*powers[i]
            # factor <= v/S - h/D * l/S * disc/S / A.
            den=35*D*S*S
            base=int(beta*S)
            assert F(base,S)==beta
            cost=0
            for k,mass,v,l0 in support:
                portion=0
                for h,weight in hist[k]:
                    num=35*D*S*v-8*h*l0*disc
                    if num<=0:continue
                    j=bisect_left(powers,up(base*den,num))
                    portion+=weight*(Q[j]*num-P[j]*base*den)
                cost+=portion*mass
            total+=F(cost,den*S**4)
        print(H,float(total-start),float(total),ratio/S,flush=True)
        prev=H
    overflow=F(moment*S**38,low[K]**39)
    tail=F('.00014')*F(ratio,S)
    print('over tail',float(overflow),float(tail))
    slope=(1-beta-fee+2*err)/beta
    print('slope',float(slope))
    assert F('.1116294')<slope and 0<1-beta-fee and slope*F('8.95')<1
    assert fee<F('.009600514') and err<F('.000136209')
    assert total<F('.001364502') and overflow<F(2,10**11) and tail<F('.000181106')
    assert F('.02490777')+(1+slope)*F('.005421')>F('.030933078776')
    for k,v in [(20,20287),(18,21887)]:
        u=1-F(v,28800)
        lower=((1-beta-fee)*u-err*(1-2*u)-total-overflow-tail)/beta
        print(k,float(lower))
        assert lower>F('.03110940' if k==20 else '.02490777')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    power40=[w**40 for w in powers]
    main()
