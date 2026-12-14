"""Split F5 certificate. Based on verify_f5_split and verify_degree_credits."""
from collections import defaultdict
from math import floor, ceil
from verify_degree_credits import F, P, up, powbound, prime, depth, step, extend
T = 100000


def prefix_batch(hist,e,n,d):
    # Same as k=0 in step, for n axes. No deduction needed here.
    N=5**e
    p=1/(1-d)/N
    a=powbound(1-p,n,False)
    out=defaultdict(int)
    for j in range(min(n,18)+1):
        mass=floor(P*a)
        for key,x in hist.items():
            y=x*mass//P
            if y>=10**5:
                out[key]+=y
        a*=F(n-j,j+1)*p/(1-p)
        if j==min(n,18) or floor(P*a)==0:
            break
        hist=extend(hist,e,N,max(2,depth(N,18)),0,max(10**5,10**5*P//floor(P*a)))
    return out

def calc(q,ds,E):
    M=H=F(1)
    flat={(1,0):P}
    total=F(0)
    for e in range(1,31):
        N=q**e
        n=prime(q,e)
        for n,t in (ds[e-1] if e<=len(ds) else [(n,32000)]):
            d=F(t,T)
            w=1/(1-d)
            a=w*F(3*N-1,(N-1)**2)
            g2=powbound(1+a,n)
            if e<=len(ds):
                g=powbound(1+w/(N-1),n)
                if e<=E:
                    flat=prefix_batch(flat,e,n,d)
                    credit=F(0)
                else:
                    flat,credit=step(flat,q,e,0,0,d,10**5,max(2,depth(N,18)))
                fee=M*(g-1)-w*credit/(N-1)
                assert fee>=0
                if d:
                    fee=min(fee,H*(g2-1)/a/(N-1)**2/(4*d*(1-d)))
                M=up(M*g)
            else:
                fee=H*(g2-1)/a/(N-1)**2/(4*d*(1-d))
            if e>E: total+=up(fee)
            H=up(H*g2)
    total+=3*H*F(31**4,30**5*q**31)/(1-F(32,31)**4/q)
    return total
