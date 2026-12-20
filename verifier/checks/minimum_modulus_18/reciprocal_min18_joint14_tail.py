"""Fourteen plans. Adapted from reciprocal_min18_joint88_prefix_tail.py."""
from fractions import Fraction as F
from math import prod, isqrt, factorial
from bisect import bisect_left
from itertools import product
from collections import defaultdict


plans=[(int(x),g,o) for x,g,o in map(str.split,"""24523458 11111222 01234567
14112242 01112222 01234567
11681604 11112122 01235467
11464158 11201222 30142567
11456890 11120222 40123567
7873587 10112222 01234567
6120808 11021222 20143567
4553231 11021122 20145367
2991260 01121222 10243567
2088971 01121212 01246357
1254321 11102122 30125467
898682 01112222 10234567
732231 11012122 20135467
248557 11201212 30142657""".splitlines())]
TAIL_ERR=F(".001734949")
beta=F('.88')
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

def early(plans=plans,beta=beta):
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
        support.append((J,up(mass.numerator*S,mass.denominator),
                        up(S*V[J].numerator,V[J].denominator),int(S*L[J])))
        moment+=up(mass.numerator*V[J].numerator**40*S,mass.denominator*V[J].denominator**40)
    dist[0]=S
    print('early',float(fee),float(err),float(ratio),flush=True)
    return support,dist,S,up(S*ratio.numerator,ratio.denominator),moment,fee,err

import numpy as np
D=10**12
from reciprocal_min18_p_tail88 import tables

def exact(g,m,top):
    assert g<m<=165000 and m*prod(p**t for p,t in zip((2,3,5,7),top))<2**60
    P=(2,3,5,7)
    Q=(11,13,17,19,23,29,31,37)
    js=np.arange(g+1,m+1,dtype=np.int64)
    x=np.arange(m+1,dtype=np.int64)
    masks=sum((x%p==0)*(1<<k) for k,p in enumerate(Q))
    cols=np.arange(256)
    prefix=np.cumsum((masks[:,None]&cols)==masks[:,None],axis=0,dtype=np.int32)
    prefix-=prefix[0].copy()
    # Precombine J with support of j on Q. Prefix indices are multiples of no Q prime restriction.
    allowed=masks[js,None]|cols
    powers=[]
    for p in P:
        a=np.full_like(js,p)
        while (js%a==0).any():a[js%a==0]*=p
        powers.append(a)
    res=[defaultdict(int) for _ in range(256)]
    base=sum(D//i for i in range(1,g+1))
    for vv in product(*(range(t+1) for t in top)):
        weight=prod(F(1,p**i)*(F(p-1,p) if i<t else 1) for p,i,t in zip(P,vv,top))
        z=np.zeros((len(js),256),dtype=np.int32)
        factors=[1]
        for p,a,i,t in zip(P,powers,vv,top):
            if i<t:factors+=[-f*a*p**i for f in factors]
        for f in factors:
            idx=(js-1)//abs(f)
            if np.all(f>0):z+=prefix[idx[:,None],allowed]
            else:z-=prefix[idx[:,None],allowed]
        assert z.min()>=0 and z.max()<m
        values=base+(D//js)@(z<g)
        for d,v in zip(res,values.tolist()):d[v]+=weight
    assert all(sum(d.values())==1 for d in res)
    return [[(v,up(w.numerator*S,w.denominator)) for v,w in d.items()] for d in res]

def main(plans=plans,beta=beta,budget=TAIL_ERR,*,check_prefix=False):
    if not __debug__:raise RuntimeError('Assertions required')
    power40=[w**40 for w in powers]
    support,dist,disc,ratio,moment,fee,err=early(plans,beta)
    flags=bytearray([1])*(10**8+1)
    for i in range(2,isqrt(len(flags))+1):
        if flags[i]:flags[i*i::i]=bytes((len(flags)-1-i*i)//i+1)
    assert sum(flags[2:])==5761455
    from reciprocal_prime_blocks import check as check_uniform_tail
    check_uniform_tail()
    from reciprocal_prime_blocks import exp_upper
    N=5761456
    L=F('16.6')
    assert exp_upper(F('15.55'))<N and exp_upper(F('2.74'))<F('15.55')
    assert F(1,1-6/(N*L))<F('1.00001')
    M=S
    for p in range(2,len(flags)):
        if flags[p]:M=up(M*p,p-1)
    assert M<33*S
    uniform=F('.61')*33**3*F('1.00001')/(N*L**2)*(F(1,N)+sum(F(factorial(4),factorial(4-j))/L**j for j in range(5)))
    print('uniform',float(uniform),flush=True)
    total=F(0)
    prev=37
    ends=[47,61,79,101,131,167,227,317,431,631,937,1409,2203,3500,5500,9000,16000,30000,60000,120000,250000,500000,1000000,2000000,4000000,7000000,10**7,16*10**6,25*10**6,40*10**6,65*10**6,10**8]
    quotas=[3,4,5,6,7,8,9,11,14,18,24,33,46,68,96,135,210,350,600,1100,2100,3800,7000,13000,23000,40000,55000,80000,125000,190000,280000,430000]
    assert len(ends)==len(quotas) and ends[-1]==10**8
    for H,g in zip(ends,quotas):
        if g<=3800:hist=exact(g,min(prev,max(240,6*g)),(4,3,2,2) if g<=600 else (2,2,1,1))
        elif g>55000:hist=[[(sum(D//i for i in range(1,g+1)),S)]]*9
        else:hist=tables(g,min(prev,max(110,2*g)),(4,3,2,2) if g<=600 else (2,2,1,1))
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
                moment=up(moment*(a*S+up(power40[k],S**39)),a*S)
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
                for h,weight in hist[k if g<=3800 else k.bit_count()]:
                    num=35*D*S*v-8*h*l0*disc
                    if num<=0:continue
                    j=bisect_left(powers,up(base*den,num))
                    portion+=weight*(Q[j]*num-P[j]*base*den)
                cost+=portion*mass
            total+=F(cost,den*S**4)
        print(H,float(total-start),float(total),ratio/S,flush=True)
        if check_prefix and H==101:
            assert total>F('.00084299')
        if check_prefix and H==131:
            assert total>F('.00090926')
        if check_prefix and H==167:
            assert total>F('.00096278')
        prev=H
    overflow=F(moment*S**38,low[K]**39)
    tail=uniform*F(ratio,S)
    print('over tail',float(overflow),float(tail))
    print('total cost',float(total+tail+overflow))
    assert total+overflow+tail<budget
    return fee,err,total+overflow+tail
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    main()
