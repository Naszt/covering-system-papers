"""Distorted valuation compression. Reuses the old projection/tail inequalities."""
from fractions import Fraction as F
from math import prod, isqrt, factorial
from bisect import bisect_left
from itertools import product
from collections import defaultdict

plans=[(16585367,'11011122','20134567'),(4323487,'11111111','01234576'),
       (13791089,'11101112','30124657'),(14144888,'10111222','10234567'),
       (31115359,'11111212','01234657'),(17321157,'01111122','01235467'),
       (2718653,'11111121','01234576')]
beta=F('.88897188')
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
    for J in range(256):
        mass=A/prod(p-1 for i,p in enumerate(ps) if J>>i&1)
        if J:
            e=C[J]-beta
            assert D[J]>=0
            fee+=mass*(max(0,e)+max(0,e-D[J]/A))
            err+=mass*max(0,e-F(3,2)*D[J]/A)
        k=bisect_left(low,up(S*V[J].numerator,V[J].denominator))
        assert k<=K
        dist[k]+=up(S*mass.numerator,mass.denominator)
        moment+=up(mass.numerator*powers[k]**40,mass.denominator*S**39)
    print('early',float(fee),float(err),float(ratio),flush=True)
    disc=min(l/v for l,v in zip(L,V))/A
    return dist,int(S*disc),up(S*ratio.numerator,ratio.denominator),moment,fee,err

def ranks(g,limit):
    top=(4,3,2,2) if g<=95 else (2,1,0,0)
    P=(2,3,5,7)
    end=min(limit,max(110,2*g))
    assert g<=end
    # For j>g rank by the forbidden prime powers of smaller divisors.
    base=sum(S//j for j in range(1,g+1))
    info=[]
    for j in range(g+1,end+1):
        powers0=[]
        for p in P:
            t=p
            while j%t==0:t*=p
            powers0.append(t)
        info.append((j,powers0))
    hist=defaultdict(F)
    for vv in product(*(range(t+1) for t in top)):
        weight=F(1)
        for p,i,t in zip(P,vv,top):
            weight/=p**i
            if i<t:weight*=F(p-1,p)
        h=base
        for j,pows in info:
            factors=[1]
            for p,i,t,v in zip(P,vv,top,pows):
                if i<t:factors+=[-x*v*p**i for x in factors]
            rank=sum((1 if m>0 else -1)*((j-1)//abs(m)) for m in factors)
            if rank<g:h+=S//j
        hist[h]+=weight
    assert sum(hist.values())==1
    return hist

def main():
    dist,disc,ratio,moment,fee,err=early()
    flags=bytearray([1])*(10**7+1)
    for i in range(2,isqrt(len(flags))+1):
        if flags[i]:flags[i*i::i]=bytes((len(flags)-1-i*i)//i+1)
    assert sum(flags[2:])==664579
    from reciprocal_prime_blocks import check as check_uniform_tail
    check_uniform_tail()
    total=F(0)
    prev=37
    for H,g in zip([53,83,139,229,431,809,1669,4001,10000,30000,100000,300000,1000000,3000000,10**7],
                   [3,4,5,7,11,17,27,50,95,200,500,1200,3200,9000,23000]):
        hist=ranks(g,prev)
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
            for h,weight in hist.items():
                num=S*S-h*disc
                assert num>0
                j=bisect_left(powers,up(beta.numerator*S**3,beta.denominator*num))
                total+=weight*F(Q[j]*num*beta.denominator-P[j]*beta.numerator*S**3,beta.denominator*S**4)
        print(H,float(total-start),float(total),ratio/S,flush=True)
        prev=H
    overflow=F(moment*S**38,low[K]**39)
    tail=F('.00014')*F(ratio,S)
    print('over tail',float(overflow),float(tail))
    u=F(589,1800)
    slope=(1-beta-fee+2*err)/beta
    print('slope',float(slope),float(1/slope))
    lower=((1-beta-fee)*u-err*(1-2*u)-total-overflow-tail)/beta
    print('lower',float(lower))
    assert fee<F('.01563334') and err<F('.00047439')
    assert total<F('.00186796') and overflow<F(2,10**12)
    assert tail<F('.00017502')
    assert 0<1-beta-fee and slope*F('9.2')<1
    assert lower>F('.03263138')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    power40=[w**40 for w in powers]
    main()
