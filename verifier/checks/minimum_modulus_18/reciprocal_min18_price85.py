"""Reprice p>37 at beta=.85. Arithmetic loop adapted from reciprocal_min18_tail.py."""
from reciprocal_min18_tail import (early, S, K, low, up, powers, tables, D)
from fractions import Fraction as F
from math import isqrt, factorial
from collections import defaultdict
from bisect import bisect_left

beta=F(17,20)

def main():
    # The distribution and moments do not depend on beta. Discard the old fees.
    support,dist,disc,ratio,moment,_,_=early()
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
    print('combined',float(total+overflow+tail))
    assert total+overflow+tail<F('.00522')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    power40=[w**40 for w in powers]
    main()
