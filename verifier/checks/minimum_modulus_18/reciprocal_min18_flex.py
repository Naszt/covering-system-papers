"""Second divisor credit, allocated on the lattice of capped valuations.
Numerical min cuts propose multipliers. Final payment uses exact rational budgets.
"""
from reciprocal_min18_even_dual import A,F,terms,TAIL_ERR,beta,B_EXCESS
from math import prod
from itertools import product,combinations
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow,breadth_first_order

@lru_cache(None)
def lattice(keys):
    ps=(2,3,5,7)
    M=(5,3,2,1)
    idx={b:i for i,b in enumerate(keys)}
    cells={}
    for v in product(*(range(m+2) for m in M)):
        def clip(i):return prod(p**min(m,e-(p==i)) for p,m,e in zip(ps,M,v))
        targets=tuple(sorted({idx[clip(p)] for p,e in zip(ps,v) if e}))
        if not targets:continue
        wt=prod(F(p,p-1) if e==m+1 else F(1) for p,m,e in zip(ps,M,v))/prod(p**e for p,e in zip(ps,v))
        cells[targets]=cells.get(targets,F(0))+wt
    assert sum(cells.values())==A-1
    return tuple(cells.items())

def line_flow(pr,u=.269,report=False):
    assert sum(w for r,h,w in pr.values())==A and len(pr)==144
    cells=lattice(tuple(pr))
    r,eta,w=np.array([[float(x),float(y),float(t)] for x,y,t in pr.values()]).T
    w2=np.array([float(t) for a,t in cells])
    n=len(w);m=len(w2);z=float(A)
    i,j=np.array([(i,j) for j,(a,t) in enumerate(cells) for i in a]).T
    src=n+m;dst=src+1
    row=np.r_[np.full(n,src),i,n+np.arange(m)]
    col=np.r_[np.arange(n),n+j,np.full(m,dst)]
    scale=10**9
    inf=np.full(len(i),10**9)
    slope=cost=F(0)
    for e,d,g,den in terms():
        base=(float(e)-float(d)*r-float(g)*eta)*w
        if base.max()<0 and all(e<=d*a+g*b for a,b,_ in pr.values()):continue
        c0=base+float(g)*(.5+eta)*w
        c1=w*(r-1/z)
        def evaluate(x,y,final=False):
            c=c0+c1*(x+y)
            t=w2*(float(g)+y/z)
            graph=csr_matrix((np.r_[np.maximum(0,c*scale).astype(np.int64),inf,(t*scale).astype(np.int64)],(row,col)),shape=(n+m+2,n+m+2))
            sol=maximum_flow(graph,src,dst)
            if final:return sol.flow
            mask=np.zeros(dst+1,bool)
            mask[breadth_first_order(graph-sol.flow,src,return_predecessors=False)]=True
            b=mask[:n];a=mask[n:src]
            q=w2[a].sum()
            return c[b].sum()-t[a].sum()+u*(x+2*y), (c0[b].sum()-float(g)*q,c1[b].sum()+u,c1[b].sum()+2*u-q/z)
        planes=[(0.,u,2*u)]
        D=float(d);x=y=0.
        for it in range(14 if den<12000 else 1):
            val,plane=evaluate(x,y)
            if val<=max(a+b*x+c*y for a,b,c in planes)+1e-7:break
            if den>=12000:break
            planes.append(plane)
            candidates=[(0.,0.),(D,0.),(0.,D)]
            for (a,b,c),(f,h,l) in combinations(planes,2):
                p,q,s=f-a,b-h,c-l
                if abs(q)>1e-13:candidates.append((p/q,0.))
                if abs(s)>1e-13:candidates.append((0.,p/s))
                if abs(q-s)>1e-13:
                    xv=(p-s*D)/(q-s);candidates.append((xv,D-xv))
                for aa,bb,cc in planes:
                    v,t,k=aa-a,b-bb,c-cc
                    det=q*k-s*t
                    if abs(det)>1e-13:candidates.append(((p*k-v*s)/det,(q*v-t*p)/det))
            x,y=min(((X,Y) for X,Y in candidates if X>=0 and Y>=0 and X+Y<=D+1e-11),
                    key=lambda xy:max(a+b*xy[0]+c*xy[1] for a,b,c in planes))
        X=min(d,F(int(x*10**11),10**11));Y=min(d-X,F(int(y*10**11),10**11))
        assert X>=0 and Y>=0 and X+Y<=d
        slope+=(X+2*Y)/den
        debt=[wt*(e+g/2-(d-X-Y)*q-(X+Y)/A) for q,eta0,wt in pr.values()]
        if g or Y:
            flow=evaluate(float(X),float(Y),True).tocsc()
            for k,(targets,wt) in enumerate(cells):
                left=wt*(g+Y/A)
                for p in range(flow.indptr[n+k],flow.indptr[n+k+1]):
                    a=int(flow.indices[p]);amount=int(flow.data[p])
                    if amount<=0:continue
                    assert a in targets
                    move=min(left,F(amount,scale))
                    debt[a]-=move
                    left-=move
                assert left>=0
        price=sum(max(F(0),b) for b in debt)
        if report and den<300:print(den,float(X),float(Y),float(price/den),flush=True)
        cost+=price/den
    scale0=1-beta-slope
    assert scale0>0
    return 1-(beta*B_EXCESS+TAIL_ERR+cost)/scale0,beta/scale0
