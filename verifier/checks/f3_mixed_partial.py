"""Mixed targets with an extra input outside a single word. Exploratory."""
from f3_five_quadratics import *
def h22(axis):
    mid,y=(axis+2)%3,(axis+1)%3
    q=next(z for z in Q if t.PAIR[z-3][2]==y)
    a=next(z for z in Q if t.PAIR[z-3][2]==axis)
    b=next(z for z in Q if z not in (a,q))
    # a=Q1 or Q3; q=Q3 or Q2; b=Q2 or Q1. a omits 1 on E_mid, b on S_mid.
    regular,low=mi._bundles(axis,mid)
    def binary(f):return all(r.get(y,ROOT).exit is not None for r in f)
    bins=[f for f in regular if binary(f)]
    free=[f for f in regular if not binary(f) and mid not in f[0]]
    both=[f for f in regular if not binary(f) and mid in f[0]]
    def place(f,j,d,m=None,h=None,k=None):
        return [r|{j:Part((),d if d!=-1 else (7,5)[r[y].exit])}|
                ({mid:m}if m is not None else {})|
                ({h:Part((),k)}if h is not None else {})for r in f]
    digits=(0,2,3,4,6)
    groups=list(regular)
    for i in (0,5):
        groups.append(t.arrow(q,(),digits,(free+both)[i:i+5])+place(bins[i//5],q,-1))
    last=t.arrow(q,(),digits[:2],both[4:])+place(bins[-1],q,-1)
    for p,on,off,j in ((a,S[mid],E[mid],3),(b,E[mid],S[mid],4)):
        prior=(free+both[1:]+bins)
        groups.append(t.arrow(p,(),SEVEN,prior[:7])+place(both[0],p,1,on))
        groups.append(t.arrow(p,(),SEVEN,prior[7:])+
                       [r for f,d in zip(both,digits)for r in place(f,q,d,on,p,1)]+
                        place(bins[0],q,-1,None,p,1))
        last+=place(both[0],p,7,off)
        for f,k in zip(free,SEVEN[:6]):
            last+=place(f,q,j,None,p,k)
        last+=place(both[5],q,j,on,p,7)+place(bins[1],q,j,None,p,1)
        for f,k in zip(both,SEVEN[:6]):
            last+=place(f,q,6,off,p,k)
    return groups+[last]
def hmore(axis):
    mid,y=(axis+2)%3,(axis+1)%3
    q=next(z for z in Q if t.PAIR[z-3][2]==y)
    def exits(j):return [Part(w,d)for w in mi._words(j)for d in (0,1)]
    bank=[r for r in mi._bundles(axis,mid)[0]if all(mid not in v for v in r)]
    assert len(bank)==6
    z1,z2=[Part(S[y].word,d)for d in (0,1)]
    bank.append([{y:z1},{y:z2,axis:Part((2,))}])
    def attach(r,ex):return {mid:ex}|r
    steps=exits(mid)
    selected=[attach(r,d)for d,f in zip(steps,bank)for r in f]
    selected+=[attach(r,steps[7])|{q:Part((),k)}for k,f in zip(SEVEN,bank)for r in f]
    return selected
def h23partial(axis):
    mid,y=(axis+2)%3,(axis+1)%3
    rows=hmore(axis)
    a=[Part(w,d) for w in mi._words(axis)for d in (0,1)]
    order=a[3:]
    low=mi._bundles(axis,mid)[1]
    rows+=[r|{axis:d}for d,f in zip(order,low)for r in f]
    goal=goals5()[axis+1][0]|{mid:S[mid],axis:Part((2,t.H[axis]))}
    def shorten(f):
        out=[]
        for r in f:
            v=r.get(mid)
            if v==L[mid]:out.append(r|{mid:S[mid]})
            if v in (L[mid],E[mid]):
                out.extend(r|{mid:Part(w)}for w in ((2,t.H[mid]),(2,2,t.H[mid])))
            else:out.append(r)
        return out
    return [shorten(f) for f in h22(axis)+[rows]],goal
def uspecial():
 b=mi.triangular21u()
 b[11]=b[11][1:]
 b[13]=b[13][:2]
 b.append([{0:Part(w),1:S[1]} for w in ((2,1),(2,2,1))])
 return b

def banks():
    bs=b5()
    for i in (1,2):bs[i+1]=h23partial(i)[0]
    bs[6]=mi.triangular22v(shared=True)
    return bs

def initial():
    bs=banks()
    return base+[r for i,col in enumerate(bs,6)for r in t.arrow(i,(),range(len(col)-1),col[1:])]
if __name__=="__main__":
    bs=banks()
    for i in (1,2):
        b,g=h23partial(i)
        assert covered(b[-1]+[g],goals5()[i+1])
    for j,f in enumerate(uspecial()):
        assert covered(f+bs[6][{11:4,13:3,21:10}[j]]if j in (11,13,21)else f,goals5()[4])
    for i in (2,6,8,12):assert covered(bs[6][i],goals5()[4])
    print(t.inspect(initial(),DEG,cap))

