"""Second divisor credit, allocated on actual integers through 150000.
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
def finite(keys,limit):
    ps=(2,3,5,7)
    M=(5,3,2,1)
    idx={b:i for i,b in enumerate(keys)}
    bs=[(1,1)]
    for p,m in zip(ps,M):
        old=bs;bs=[]
        for b,t in old:
            a=1
            while b*a<=limit:
                bs.append((b*a,t*min(a,p**m)))
                a*=p
    cells={}
    mass=[F(0)]*len(keys)
    ids=[]
    for i,(b,t) in enumerate(bs):
        mass[idx[t]]+=F(1,b)
        ids.append(idx[t])
        for p in ps:
            if b*p<=limit:cells.setdefault(b*p,[]).append(i)
    assert len(cells)==len(bs)-1 and len(set(b for b,t in bs))==len(bs)
    assert all(1<num<=limit for num in cells)
    return np.array(ids),[b for b,t in bs],mass,tuple((tuple(ls),n) for n,ls in cells.items())

def line_flow(pr,u=.269,report=False):
    assert sum(w for r,h,w in pr.values())==A and len(pr)==144
    ids,bs,mass,cells=finite(tuple(pr),150000)
    r,eta,w=np.array([[float(x),float(y),float(t)] for x,y,t in pr.values()]).T
    r=r[ids];eta=eta[ids];w=1./np.array(bs)
    w2=np.array([1./t for a,t in cells])
    n=len(w);m=len(w2);z=float(A)
    i,j=np.array([(i,j) for j,(a,t) in enumerate(cells) for i in a]).T
    src=n+m;dst=src+1
    row=np.r_[np.full(n,src),i,n+np.arange(m)]
    col=np.r_[np.arange(n),n+j,np.full(m,dst)]
    scale=2*10**9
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
        raw=[e+g/2-(d-X-Y)*q-(X+Y)/A for q,eta0,wt in pr.values()]
        tails=[wt-bw for (q,eta0,wt),bw in zip(pr.values(),mass)]
        assert min(tails)>=0
        price=sum(max(F(0),a-(g+Y/A)*(F(1,2)+eta0))*b for a,b,(_,eta0,_) in zip(raw,tails,pr.values()))
        rounded=[-((-x.numerator*scale)//x.denominator) for x in raw]
        debt=[-((-rounded[k.item()])//b) for k,b in zip(ids,bs)]
        if g or Y:
            flow=evaluate(float(X),float(Y),True).tocsc()
            budget=int(scale*(g+Y/A))
            for k,(targets,num) in enumerate(cells):
                left=budget//num
                for p in range(flow.indptr[n+k],flow.indptr[n+k+1]):
                    a=int(flow.indices[p]);amount=int(flow.data[p])
                    if amount<=0:continue
                    assert a in targets and num%bs[a]==0 and num//bs[a] in (2,3,5,7)
                    move=min(left,amount)
                    debt[a]-=move
                    left-=move
                assert left>=0
        price+=F(sum(max(0,b) for b in debt),scale)
        if report and den<300:print(den,float(X),float(Y),float(price/den),flush=True)
        cost+=price/den
    scale0=1-beta-slope
    assert scale0>0
    return 1-(beta*B_EXCESS+TAIL_ERR+cost)/scale0,beta/scale0
