"""F_5[x], distinct monic nonconstant moduli, full powers, pointwise multiplicity.
Run without -O. Default also replays the degree-eight upper certificate.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sys
from verify_f5_schedule import analytic, batches

def baseline(E,N,K):
    S=10**14
    U=[0]*(N+1)
    for e in range(E,1,-1):
        p=5**e
        h=p-1
        for n,t in reversed(batches[e-1]):
            for _ in range(n):
                old=U[:]
                for v in range(1,N+1):
                    d=sum((old[min(N,(k+1)*v)]-old[min(N,k*v)])//p**k for k in range(1,K+1))
                    room=t*h-100000*v
                    if room<=0:
                        U[v]+=(100000*h*d-room*S)//(h*(100000-t))
                    else:
                        U[v]+=h*d//(h-v)
                assert U==sorted(U)
    print('rank-one lower integer',U[1])
    return U[1]

def verify():
    assert batches[:3]==[[(5,0)],[(1,16667),(7,25000),(2,33333)],
                          [(13,25806),(13,29032),(3,32258),(11,38710)]]
    u=F(29,10000)
    assert baseline(3,256,6)==292009326096>=u*10**14
    J=F(30792,10**6)
    p=F(1,4)
    def bin_mass(n,k,t=p):
        return comb(n,k)*t**k*(1-t)**(n-k)
    def above(n,k,t=p):
        return sum(bin_mass(n,i,t) for i in range(k,n+1))
    def lower(k):
        return sum(max(0,i-k)*bin_mass(5,i) for i in range(6))+10*p*p*above(3,k)
    b=lower(3)
    b2=lower(2)
    assert b==F(27,1024) and b2==F(223,1024)
    a=above(4,3)+6*p**4
    h=above(4,2,F(1,5))
    assert a==F(19,256) and h==F(1808,10000)
    D=F(42,1000)
    assert a<h and (J-b)/(h-a)<D
    P=F(9,64)-D/2
    assert b+P/25>J
    M=F(3,4)
    assert P>2*M/16 and F(7,8)*(P-2*M/16)+M/16>=F(1,16)
    for mask in range(64):
        edges={edge for j,edge in enumerate(combinations(range(4),2)) if mask>>j&1}
        tri=sum(all(edge in edges for edge in combinations(t,2)) for t in combinations(range(4),3))
        assert tri<=max(0,len(edges)-2)
    B=F(1,1280)
    occ=[F(1,5),F(1,20),0,0,0]
    for colors in product(range(5),repeat=4):
        val=sum(t*colors.count(i)*p+(F(1,5)-t)*comb(colors.count(i),2)*p*p
                for i,t in enumerate(occ))/16
        assert val>=B
    A=a+40*B
    # W2 loses at most D+6*p^2*D and m2.
    slope=(1-u)*A+u*(1+6*p*p)
    assert slope<(1-u)*h and slope<1 and (1-u)*F(5,64)+u<1
    bound=(1-u)*(b+5*B)+u*b2
    gap=bound-J
    assert gap>0
    print('required excess',bound,float(bound),'gap',gap,float(gap))

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--local'])
    if not sys.argv[1:]:
        analytic()
    verify()
