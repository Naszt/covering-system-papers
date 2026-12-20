"""D3 with 56 in 3b. Based on d3_need60, with pure powers of two deleted."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps

# Subsets of {3,5,7} use bit values 1,2,4.
order = [1,4,2,3,5,6,7]
def penalty(coeff):
    return np.array([[coeff[i] if not i&j and order.index(i)>order.index(j)
                      else 0 for j in range(1,8)] for i in range(1,8)],dtype=np.int64)

def check(fix,cap,limit,missing=(),odd=(),even=()):
    a,b,c=caps(18)
    a=list(a)
    b=list(b)

    def typ(n):return sum(i for i,p in [(1,3),(2,5),(4,7)] if n%p==0)
    for omit in missing:
        if omit%4:(b if omit%2==0 else a)[typ(omit)]-=F(1,omit)
        elif omit:fix=fix+[(omit,typ(omit),-1)]
    a=tuple(a)

    b=tuple(b)
    l=tuple(x/4 for x in caps(5)[0])
    e=tuple(x-y for x,y in zip(c,l))
    assert min(e)>=0 and a[0]==b[0]==l[0]==0
    R,Q=[0]*8,[0]*8
    for i in reversed(order):
        R[i]=int(cap-sum(R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    for i in reversed(order):
        Q[i]=int(cap-sum(Q[j]*4*l[j]+R[j]*(a[j]+2*b[j]) for j in order if not j&i))
    assert min(R+Q)>=0
    assert R[3]==R[5]==cap
    # Later events may charge a marked event only on disjoint odd supports.
    for i in order:
        later=[j for j in order if not j&i and order.index(j)>order.index(i)]
        assert R[i]+sum(R[j]*(a[j]+2*b[j]) for j in later)<=cap
        assert Q[i]+sum(Q[j]*4*l[j] for j in later)+sum(
            R[j]*(a[j]+2*b[j]) for j in order if not i&j)<=cap

        assert sum((R[j]*(a[j]+2*b[j])+Q[j]*4*l[j])
                   for j in order if not i&j)<=cap

    D=lcm(*(x.denominator for x in a+b+c+l+e))
    assert sum(a)+2*sum(b)<1 and 4*sum(l)<1 and sum(c)<1
    D=lcm(D,907200,*missing,*odd,*even)
    assert 50000*D*D<2**63

    def ints(seq):
        return np.array([int(x*D) for x in seq],dtype=np.int64)
    mask=np.array([[int(not i&j) for j in range(8)] for i in range(1,8)],dtype=np.int64)

    def choices(i):
        h=2*int(b[i]*D)
        lo=sum(2*D//m for m in (18,30,42)+even if typ(m)==i)
        hi=sum(2*D//m for m in odd if typ(m)==i)
        assert lo+hi<=h
        return [(lo,hi),(lo,h-lo),(h-hi,hi)]
    ys=np.array(list(product(*(choices(i) for i in range(1,8)))),dtype=np.int64).transpose(2,0,1)


    B,C=penalty(R),penalty(Q)
    den=400*D*D
    cut=int(den*limit)
    assert cut==den*limit
    best=0

    yp=np.zeros((4,7),dtype=np.int64)
    xp=np.zeros((4,8),dtype=np.int64)
    L=4*ints(l[1:])
    E=4*ints(e)
    E[0]=0
    for n,i,h in [(20,2,1),(24,1,3),(28,4,-1),(40,2,1),(56,4,3)]+list(fix):
        assert D%n==0 and n%4==0 and i==sum(k for k,p in [(1,3),(2,5),(4,7)] if n%p==0)
        if n%8==0:
            E[i]-=4*D//n
            if h>=0:xp[h,i]+=4*D//n
        else:
            L[i-1]-=4*D//n
            if h>=0:yp[h,i-1]+=4*D//n
    assert min(E)>=0 and min(L)>=0
    for bits in product(*[range(2) for i in range(1,8)]):
        x=ints(a[1:])*bits
        Z=ys+x
        W=100*D-(Z*np.array([R[1:],R[1:]])[:,None,:])@mask
        base=2*np.sum(Z*(100*D-Z@B),axis=(0,2))
        X=W[[0,1,0,1],:,:]-((yp*Q[1:])@mask)[:,None,:]
        Y=W[[0,1,0,1],:,1:]-(yp@(C+C.T)+xp@mask.T*Q[1:])[:,None,:]
        base+=(xp[:,None,:]*X).sum(axis=(0,2))+(yp[:,None,:]*(W[[0,1,0,1],:,1:]-(yp@C)[:,None,:])).sum(axis=(0,2))
        upper=base+np.maximum(0,X.max(axis=0))@E+np.maximum(0,Y.max(axis=0))@L
        for idx in np.flatnonzero(upper>cut):
            if upper[idx]<=best:continue

            opts=[[j for j in range(4) if Y[j,idx,i]>0 and L[i]]+[4] for i in range(7)]
            d=np.array(list(product(*opts)))

            y=np.array([d==j for j in range(4)],dtype=np.int64)*L
            w=X[:,idx,None,:]-(y*Q[1:])@mask
            val=base[idx]+np.sum(y*(Y[:,idx,None,:]-y@C),axis=(0,2))+np.maximum(0,w.max(axis=0))@E
            best=max(best,int(val.max()))
    return F(max(best,cut),den)

from reciprocal_min18_odd30_twenty_two import F,price,beta,B_EXCESS,TAIL_ERR
from itertools import product,combinations
from math import prod,lcm,gcd
def proj(n,a,b,inc=(),loc={},tr={},five=False):
    rows=[m for m in [18,20,24,30,36,40,42,48,*inc] if m!=n]
    fixed=dict.fromkeys(rows,(1,0))
    for m in (18,30,36,42,54):fixed[m]=(2,0)
    fixed.update({20:(4,1),24:(8,3),32:(8,7),40:(4,1),48:(8,3),80:(2,1),96:(2,1),100:(4,1)})
    fixed.update(loc)
    trit={18:0,30:1,42:2,36:0,54:0,24:a,48:b}
    trit.update(tr)
    def val(b,h,a):
        active=[]
        for n in rows:
            d=gcd(n,b)
            if d%5==0 or d%7==0: continue
            if (d&-d)>fixed[n][0] or (h-fixed[n][1])%(d&-d):continue
            if d%3==0 and (d%9==0 or trit.get(n)!=a):continue
            active.append(n)
        q=sum((F(gcd(b,n),n) for n in active),F(0))
        for x,y in combinations(active,2):
            L=lcm(x,y)
            if (x%2==0 and y%2==0 and fixed[x][0]>=2 and fixed[y][0]>=2 and (fixed[x][1]-fixed[y][1])%2):continue
            if x in trit and y in trit and trit[x]!=trit[y]:continue
            if L>8*max(x,y):q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    depth=6
    for i,j,k,l in product(range(depth+1),range(4),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,32)) for a in range(gcd(b,3)))
        if 54 in rows and i==1 and j==2 and k==l==0:r=max(r,F(1,7))
        if five and b in (20,40):r=max(r,F(1,21))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==3),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)




def main():
    if not __debug__:raise RuntimeError
    p=F('8.33')
    T=F('.7059')
    fx=[(48,1,3)]
    def test(lim,omit=(),odd=(),fix=(),cap=833):
        lim=F(lim)
        assert check(fx+list(fix),cap,lim,omit,odd)<=lim,(omit,odd,fix)
    assert check([],995,T,(48,))<=T
    assert check([(48,1,1)],995,T)<=T
    test(T,(54,),cap=995)
    test(T,odd=(54,),cap=995)
    test(T,(60,),cap=995)
    Q=F('.725587')
    test(Q)
    t0=(54,56,60)
    v=F('.71858')
    for a,b in product(range(3),repeat=2):
        if a==b:continue
        r=proj(0,a,b,t0,{56:(8,7)})
        print(a,b,float(r),flush=True)
        assert r>v
        if b==1:assert r>F('.71876')
    inc=(45,72,75,80,84,90,96,105,108,120,126)
    for m in inc:test(v,(m,))
    for m in (90,126):test(v,odd=(m,))
    test('.711252',(45,))
    assert F('.711252')+F(1,45)-p*(F(1,630)+F(1,2520))<v
    assert F('.711252')+F(1,45)-p*(F(1,720)+F(1,2520))<F('.71876')
    assert F(1,1050)+F(1,4200)+F(1,1200)>1/(p*75)
    loc={56:(8,7),80:(4,1),90:(2,0),96:(8,3),126:(2,0)}
    tr={45:1,75:1,90:1,126:2}
    def low(ms,five=False):
        return min(proj(0,a,b,ms,loc,tr,five) for a,b in [(0,2),(2,0)])
    v1=low(t0+inc)
    print('round 1',float(v1),flush=True)
    assert v1>F('.72376')
    extra=(100,112,135,144,162,168,180,192,210,216)
    for m in extra:test('.72376',(m,))
    for h in (0,2):test('.72376',fix=[(100,2,h)])
    test('.72376',odd=(162,))
    tr[162]=0
    loc[162]=(2,0)
    v2=low(t0+inc+extra)
    print('round 2',float(v2),flush=True)
    assert v2>F('.7246')
    for m,L in ((80,1200),(105,1680)):
        lim=F('.718327') if m==80 else F('.716063')
        test(lim,(m,))
        assert lim+F(1,m)-p/L<v2
    tr[105]=1
    loc.update({40:(8,1),80:(8,5)})
    v3=low(t0+inc+extra,True)
    print('final',float(v3),float(Q))
    assert v3>Q

if __name__=='__main__':
    main()
