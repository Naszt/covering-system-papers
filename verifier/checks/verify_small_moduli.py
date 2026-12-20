"""Eleven resampling plans and a complete infinite tail bound."""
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
TAIL_ERR=F(".001128370")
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
    assert prod(1-F(1,q*q) for q in range(2,1000) if flags[q])<F(".61")
    def exp_upper(x):return sum(x**j/factorial(j) for j in range(100))+2*x**100/factorial(100)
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

from math import lcm,gcd
from functools import lru_cache
from scipy.optimize import linprog
def caps(k):
    # Sort by the support on 3,5,7 and by v2 = 0, 1, >=2.
    rows = [[F(1), F(1,2), F(1,2)] for _ in range(8)]
    for m in range(8):
        factor = prod(p-1 for i,p in enumerate((3,5,7)) if m >> i & 1)
        rows[m] = [v/factor for v in rows[m]]
    for n in range(1,k):
        j = int(n%2 == 0)+int(n%4 == 0)
        m = sum(1<<i for i,p in enumerate((3,5,7)) if n%p == 0)
        a = n
        for p in (2,3,5,7):
            while a%p == 0:
                a //= p
        if a == 1:
            rows[m][j] -= F(1,n)
    assert all(min(row)>=0 for row in rows)
    return list(zip(*rows))


def parity(k,T,n=None):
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
    r=(1-v)/T
    print(k,n,H,L,v,float(r))
    return r

@lru_cache(None)
def terms():
    use_plans,use_beta=plans,beta
    assert sum(t for t,_,_ in use_plans)==10**8
    ps=[11,13,17,19,23,29,31,37]
    out=[]
    for J in range(1,256):
        cc=dd=hh=F(0)
        for t,gg,oo in use_plans:
            V=L=F(t,10**8)
            for i in map(int,oo):
                p=ps[i]
                g=int(gg[i])
                assert 0<=g<=2
                y=F(p-1,p-1-g)
                if J>>i&1:
                    V*=y
                    cut=L*y
                    L*=y*F(p-1,p)
                    c=V-cut*(0,1,F(3,2))[g]/A
                    d=V-cut*min(1,g)
                    k=cut*(g==2)/A
                else:L*=1-y/p
            cc+=c;dd+=d;hh+=k
        assert dd>=0 and hh>=0
        if cc<=use_beta:continue
        den=prod(p-1 for i,p in enumerate(ps) if J>>i&1)
        out.append((cc-use_beta,dd,hh,den))
    return out

def line(pr,u=.28):
    use_plans,use_beta=plans,beta
    assert sum(pr.values())==A
    q,h,w=np.array([[float(x),float(y),float(t)] for (x,y),t in pr.items()]).T
    slope=cost=F(0)
    n=len(w)
    mat=np.vstack([np.column_stack((q-1/float(A),q-(1.5+h)/float(A),-np.eye(n))),np.r_[1,1,np.zeros(n)]])
    for e,d,g,den in terms():
        costs=float(e)-float(d)*q-float(g)*h
        sol=linprog(np.r_[u,2*u,w],A_ub=mat,b_ub=np.r_[-costs,float(d)])
        assert sol.success
        x=min(d,max(F(0),F(int(sol.x[0]*10**10),10**10)))
        y=min(d-x,max(F(0),F(int(sol.x[1]*10**10),10**10)))
        assert x>=0 and y>=0 and x+y<=d
        slope+=(x+2*y)/den
        cost+=sum(weight*max(0,e-g*z-(d-x-y)*r-(x+y*(F(3,2)+z))/A)
                  for (r,z),weight in pr.items())/den
    scale=1-use_beta-slope
    assert scale>0
    return (TAIL_ERR+cost)/use_beta,use_beta/scale


targets={5:1270163,8:563089,9:563258,10:620846,12:743371,14:1672795,15:1673709,16:1681829}

def check():
    *_,a,b=early(plans,beta)
    assert (1-beta-a+2*b)/beta>F('.1116294108')
    assert (1-beta-a)/beta>F('.111')
    assert (b+F('.001128370'))/beta<F('.001418979')
    for i,w in [(1,F(0)),(2,F(2,5)),(0,F(11,20))]:
        d=F(1,2) if i else F(5,12)
        C=F('.255')+(F(1,2*5**i) if i else 0)
        a=(1+2*w)/8
        assert (1-w)*d/8+w*(F(5,32)-C/3)>=F(1,16)
        assert max(6+5*w,8*a,6*(1-w)+w*F(11,3)+(5**i if i else 0)*(1-w)/8)<=F('8.75')

def parity_gap(k,L):
    return parity(k,L)*L

def small(k,c,L):
    U=c+F(1,100)
    pr=defaultdict(F)
    for bits in product(range(2),repeat=4):
        m=prod(p for p,i in zip((2,3,5,7),bits) if i)
        h=sum(F(1,p) for p in (3,5,7) if all(m%q for q in (2,3,5) if q<p))
        w=prod(F(1,p-1) for p in (2,3,5,7) if m%p==0)
        base=F(1,k) if gcd(m,k)==1 else F(0)
        for b in range(1,1+int(1/U)):
            v=b
            for p in (2,3,5,7):
                while v%p==0:v//=p
            if v==1 and gcd(b,210)==m:
                pr[max(base,1-b*U),h]+=F(1,b)
                w-=F(1,b)
        assert w>=0
        pr[base,h]+=w
    v,t=line(pr,float(c))
    assert t>=L
    r=c/t-v
    other=F('.1116294108')*min(U,F(1,2))-F('.001418979')+F('.111')*max(0,U-F(1,2))
    assert min(r,other)>F(targets[k],10**8)
    print('gap',k,c,float(t),float(r),float(other),int(min(r,other)*10**8),flush=True)


def check_comparison():
    """Section 6. Arithmetic after the separate construction and branch certificates."""
    s, a = F(".1116294108"), F(".001418979")
    B = F("1.030933078776")
    assert F("1.030933078775084") + F(8,10**13) < B
    assert F("8.95")*s < 1
    assert 3*s/8-a > F(".04044")
    assert min(s/2-a, (s-a)/(1+17*s)) > F(".03803")
    assert (1-F(20287,28800))*s-a > F(".03157758") > B-1
    delta = B-F("1.03026")
    assert F(".00090926")-F(".000315") > F(22,25)*delta
    for L, v, bound in [("7.46",".72909",".73334"), ("7.81",".72553",".72964"),
                        ("7.48",".72891",".73360"), ("7.37",".73233",".73725"),
                        ("7.33",".73522",".74007")]:
        assert F(v)+F(L)*delta > F(bound)
    assert min(targets.values()) == 563089
    assert (F(1,32)-F(".00002349"))/F("12.488195") > F(".00250048")
    print("Section 6 arithmetic OK")


if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Assertions required')
    check()
    check_comparison()
    for k,c,L in [(5,F(1,8),4),(8,F(1,16),F("8.75")),(9,F(1,16),6),(10,F(13,192),6)]:
        small(k,c,L)
    for k in (12,14,15,16):
        L=F('8.85')
        small(k,parity_gap(k,L),L)
    if '--full' in sys.argv:main()
