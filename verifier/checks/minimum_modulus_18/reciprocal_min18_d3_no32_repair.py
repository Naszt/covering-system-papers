"""No 32. Adapted from d3_need60 and d3_exact_depth, actual binary gcd."""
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
    for n,i,h in [(20,2,1),(24,1,3),(28,4,-1),(40,2,1),(32,0,-1),(56,4,-1)]+list(fix):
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

"""D3: 48 and 32 together modulo eight. Refinement of d3_need60."""

from reciprocal_min18_odd30_twenty_two import F,price,beta,B_EXCESS,TAIL_ERR
from itertools import product,combinations
from math import prod,lcm,gcd
def proj(n,a,b,inc=(),loc={},tr={},strong=()):
    rows=[m for m in [18,20,24,30,36,40,42,48,*inc] if m!=n]
    fixed=dict.fromkeys(rows,(1,0))
    for m in (18,30,36,42,54):fixed[m]=(2,0)
    fixed.update({20:(4,1),24:(8,3),40:(4,1),48:(8,3),80:(2,1),96:(2,1),100:(4,1)})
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
            limit=336 if 64 in (x,y) or 112 in (x,y) else 8*max(x,y)
            if strong and 80 in (x,y):limit=1200
            if x in strong or y in strong:limit=2600
            if L>limit:q-=F(gcd(b,L),L)
        return max(q,F(0))
    fee=F(0)
    depth=6
    for i,j,k,l in product(range(depth+1),range(5),range(3),range(2)):
        b=2**i*3**j*5**k*7**l
        r=min(val(b,h,a) for h in range(gcd(b,32)) for a in range(gcd(b,3)))
        if 54 in rows and i==1 and j==2 and k==l==0:r=max(r,F(1,7))
        if strong:
            if b in (18,54):r=max(r,F(1,5))
            if b==36:r=max(r,F(1,16)+F(1,28))
            if b in (20,40):r=max(r,F(1,21))
        if b==1:r=F('.7059')
        if b==2:r=F('.4118')
        bonus=sum(F(1,p) for p in (3,5,7) if all(b%q for q in (2,3,5,7) if q<p))
        w=F(1,b)*prod(F(p,p-1) for p,v in [(2,i==depth),(3,j==4),(5,k==2),(7,l)] if v)
        fee+=w*price(r,bonus)

    return 1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)




def ni(case,inc=(),tr={},loc={},split=False):
    more=[m for m in (64,112) if m not in case]
    fx={m:(16,7+8*i) for i,m in enumerate(more)}
    if split:fx[48]=(16,15) if more else (8,7)
    return sorted(((proj(0,a,b,(54,60,*more,*inc),{**fx,**loc},tr)),a,b) for a,b in product(range(3),repeat=2) if split or a!=b)

fx=[(48,1,3)]
p=F('8.33')
def cap(lim,ms=(),fix=(),odd=(),coeff=833):
    lim=F(lim)
    r=check(fx+list(fix),coeff,lim,ms,odd)
    assert r<=lim,(lim,ms,fix,odd,float(r))
cases=[(),(64,),(112,),(64,112)]
ups=['.727049','.721728','.722459','.717138']
first=['.71863','.71398','.71610','.71069']
lock=(45,72,80,84,90,96,100,108)
v1=['.72046','.71653','.71846','.71401']
v2=['.72084','.71692','.71886','.71431']
s2=lock+(120,)
s3=s2+(75,105,126,144,162,168)
def start():
    T=F('.7059')
    assert check([],995,T,(48,))<=T
    assert check([(48,1,1)],995,T)<=T
    for m in [54,60]:cap(T,(m,),coeff=995)
    cap(T,odd=(54,),coeff=995)
    assert min(ni((64,112))[0][0],ni((64,112),split=True)[0][0])>F('.71069')
    for m in (64,112):
        for h in (0,2):cap('.71069',fix=[(m,int(m==112)*4,h)])
    cap('.71069',fix=[(64,0,1)])
    assert F('.721728')+F(1,64)-p/192<F('.71069')
    assert F('.722459')+F(1,112)-p/336<F('.71069')
    # Even if 64 and 112 share a binary position, project without 112.
    assert min(ni((112,))[0][0],ni((112,),split=True)[0][0])>F('.71610')
    assert F('.722459')+F(1,112)-p/448<F('.71610')

def phase(i):
    ms=cases[i]
    cap(ups[i],ms)
    r=ni(ms)[0][0]
    if ms:r=min(r,ni(ms,split=True)[0][0])
    print('Base',ms,float(r),flush=True)
    assert r>F(first[i])
    for m in lock:cap(first[i],ms+(m,))
    for h in (0,2):cap(first[i],ms,[(100,2,h)])
    loc={80:(2,1) if ms else (4,1)}
    r=ni(ms,lock,{},loc)[0][0]
    if ms:
        split=ni(ms,lock,{},loc,True)[0][0]
        print('Opposite 48',float(split),flush=True)
        bound=F(['0','.71972','.72035','.71597'][i])
        assert split>bound
        cap(bound,ms+(128,))
        if i==2:cap(bound,ms+(224,))
        if i==3:
            v=ni(ms,lock+(128,),{},{**loc,48:(16,15),128:(32,7)},True)[0][0]
            assert v>F(ups[i])
    assert r>F(v1[i])
    cap(v1[i],ms,odd=(90,))
    cap(v1[i],ms+(120,))
    loc.update({90:(2,0),126:(2,0),162:(2,0)})
    tr={90:1}
    r=ni(ms,s2,tr,loc)[0][0]
    assert r>F(v2[i])
    for m in (75,105,126,144):cap(v2[i],ms+(m,))
    for m in (126,162):cap(v2[i],ms,odd=(m,))
    q45=F(['.715019','.706806','.708776','.700563'][i])
    q75=F(['.719831','.712775','.714249','.707193'][i])
    cap(q45,ms+(45,))
    cap(q75,ms+(75,))
    hit=lambda n:sum((F(1,lcm(n,m)) for m in (64,112) if m not in ms),F(0))
    assert q45+F(1,45)-p*(hit(45)+F(1,630))<r
    tr.update({45:1,126:2,162:0})
    mid=ni(ms,s3[:-2],tr,loc)[0][0]
    for m in (162,168):cap(F(int(mid*10000),10000),ms+(m,))
    r=ni(ms,s3,tr,loc)[0][0]
    print('45B',float(r),flush=True)
    assert q45+F(1,45)-p*(hit(45)+F(1,720))<r
    assert q75+F(1,75)-p*(hit(75)+F(1,1050)+F(1,1200))<r
    tr[75]=1
    def last(rows):
        return min(t for t,a,b in ni(ms,rows,tr,loc) if 1 not in (a,b))
    r=last(s3)
    print('75B',float(r),flush=True)
    if i==1:
        cap('.72045',ms+(128,))
        assert r>F('.72045')
        loc.update({80:(4,1),128:(16,15)})
        r=last(s3+(128,))
    if ms:assert r>F(ups[i])
    else:assert r>F('.72406')
def finish():
    strong={72,84,90,96,108,120,126,144,162,168,180,192,210,216,240,252,270,288,294}
    v=F('.72406')
    for n in sorted(strong):
        cap(F('.727049')-F(1,n),(n,))
    assert F('.727049')-v<p/2600
    for m,z,c in [(80,'.718327',F(1,1200)),(105,'.720005',F(1,1680)+F(1,6720))]:
        cap(z,(m,))
        assert F(z)+F(1,m)-p*c<v
    inc=s3+(180,192,210,216,240,252,270,288,294)
    tr={45:1,75:1,90:1,105:1,126:2,162:0,84:2,72:0,144:0,108:0}
    loc={40:(8,1),80:(8,5),90:(2,0),126:(2,0),162:(2,0),72:(2,0),144:(2,0),108:(2,0),84:(2,0),64:(16,7),112:(16,15)}
    for a,b in [(0,2),(2,0)]:
        r=proj(0,a,b,(54,64,60,112)+inc,loc,tr,strong)
        print('final',a,b,float(r),flush=True)
        assert r>F('.727049')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    start()
    for i in (0,1,2,3):phase(i)
    finish()
