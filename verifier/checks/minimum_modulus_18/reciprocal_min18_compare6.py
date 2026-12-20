"""Allocate g different representatives on each actual 7-smooth integer.
The large-prime support is bounded by an upward-rounded product distribution.
"""
from reciprocal_min18_flex_finite import finite,F,A,beta,csr_matrix,maximum_flow,np
from reciprocal_min18_joint14_tail import early,S
from math import isqrt
from collections import defaultdict
from reciprocal_min18_even30_with28 import profile28
from reciprocal_min18_case30_start import pr as oddprofile
def floors():
    even=profile28((72,),{36:2,48:4,72:2},{36:1,72:1},depth={48:8},by_modulus=True)
    f={18:F('.2'),9:F('.231'),6:F(17,70),3:F('.253'),15:F(3,28),5:F('.25'),10:F(1,7)}
    odd=[]
    for h in (0,2):
        for a in (1,2):
            for j in (12,3):
                odd.append(oddprofile(a,2,1,(40,45,50,54,84,48,70,72,80,96,100,105,108),
                     {84:h,48:4,72:2,96:j},{45:0,54:0,84:2,48:1,72:1,105:2,**({96:1} if j==12 else {})},
                     (40,50,70,80,100),(54,),{48:16,**({96:16} if j==12 else {})},floors=f,by_modulus=True))
    return {b:(min(p[b][0] for p in [even]+odd),e,w) for b,(r,e,w) in even.items()}

UNIT=10**9
STEP=100
GRID=20000
MASS=10**23
def up(x,y):return -(-x//y)
def ceilf(x):return up(x.numerator,x.denominator)

def build(pr,limit=60000):
    ids,bs,mass,_=finite(tuple(pr),limit)
    assert len(bs)<2000 and limit<10**6
    r=[v[0] for v in pr.values()]
    tail=A-sum(mass)
    assert tail>=0 and sum(F(1,b) for b in bs)+tail==A
    B=np.array(bs,dtype=np.int64)
    n=len(bs)
    i,j=np.nonzero(B[None,:]%B[:,None]==0)
    row=np.r_[np.full(n,2*n),i,n+np.arange(n)]
    col=np.r_[np.arange(n),n+j,np.full(n,2*n+1)]
    def curve(g,rho,K):
        assert 0<rho<=1 and 1<=g<=7 and 0<K<=STEP
        H=sum(F(1,j) for j in range(1,g+1))
        pre=[sum(F(1,k) for k in range(1,g+1) if b*k>limit) for b in bs]
        base=np.array([int(UNIT*((1-rho)*r[idx.item()]+rho*h/A)) for idx,h in zip(ids,pre)],dtype=np.int64)
        per=int(UNIT*rho/A)//B
        assert np.max(per)*g<2**31
        out=[]
        for t in range(K+1):
            need=np.maximum(0,(up(UNIT*t,STEP)-base+B-1)//B)
            graph=csr_matrix((np.r_[need,per[j],g*per],(row,col)),shape=(2*n+2,2*n+2))
            sol=maximum_flow(graph,2*n,2*n+1)
            # Recheck payments, independent of optimality and solver totals.
            f=sol.flow[:n,n:2*n].tocoo()
            val=f.data.astype(np.int64)
            assert len(val)<=n*n and np.all(val>=0) and np.all(val<=per[f.col])
            assert np.all(B[f.col]%B[f.row]==0)
            used=np.zeros(n,dtype=np.int64);pay=used.copy()
            np.add.at(used,f.col,val)
            np.add.at(pay,f.row,val)
            assert np.all(used<=g*per) and np.all(pay<=need)
            rest=ceilf(UNIT*tail*max(0,F(t,STEP)-rho*H/A))
            out.append(int((need-pay).sum())+rest)
        return out
    return curve

def run():
    stop=131
    pr=floors()
    curve=build(pr)
    supp=early()[0]
    dist=defaultdict(int)
    for k,m,v,l in supp:
        dist[up(GRID*v,S)]+=ceilf(F(m*MASS,S)/A)
    rho=min(F(l,v) for k,m,v,l in supp)
    total=F(0)
    assert beta*GRID==int(beta*GRID)
    for p in range(38,stop+1):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
        g=next(g for end,g in ((47,3),(61,4),(79,5),(101,6),(131,7)) if p<=end)
        a=p-1
        extra=defaultdict(int)
        for v,m in dist.items():
            extra[up(v*a,a-g)]+=up(m,a)
        kmax=max(extra)
        price=curve(g,rho,up(STEP*(kmax-int(beta*GRID)),kmax))
        cost=0
        for v,m in extra.items():
            k,rem=divmod(STEP*(v-int(beta*GRID)),v)
            assert k>=0
            cost+=m*((v-rem)*price[k]+(rem*price[k+1] if rem else 0))
            dist[v]+=m
        total+=F(cost,MASS*GRID*UNIT)
        rho*=1-F(a,p*(a-g))
        print(p,len(dist),float(total),flush=True)
    assert total<F('.000315')
    return total

def compare():
    from reciprocal_min18_absolute_3026 import gain
    from reciprocal_min18_joint14_tail import TAIL_ERR
    old_prefix=F('.00090926')
    new_prefix=run()
    assert old_prefix-new_prefix>beta*gain
    print('tail budget',float(TAIL_ERR-old_prefix+new_prefix))
    print('saving above requirement',float(old_prefix-new_prefix-beta*gain))

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    import sys
    if '--full' in sys.argv:
        from reciprocal_min18_joint14_tail import main
        main(check_prefix=True)
    compare()
    from reciprocal_min18_absolute_3026 import odd,even
    odd()
    even()
