"""Parity of 72 after the twenty-row result. Uses the same projection."""
from reciprocal_min18_odd30_twenty import F, check, T, product, combinations, lcm, projection

def cases(ds):
    for a,b,c,d,e,f,g in product([0,1],[0,2,3],[0,2],ds,[0,1,2],[0,2],[1,2,3]):
        if (a==1 or g==1) and b==2:continue
        if g==1 and a==1:continue
        if (a==0)+(c==0)+(d==0)+(f==0)>2:continue
        hit=[m for m,t in [(54,c),(72,e),(48,2 if b==3 else 1),(84,g),(126,d)] if t==2]
        H=sum((F(1,lcm(75,m)) for m in hit),F(0))
        for x,y in combinations(hit,2):
            assert lcm(x,y)<=(1008 if y==126 else 9*max(x,y))
        if H>F('.00085'):continue
        yield (a,b,c,d,e,f,g),H

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    fixed=[(72,1,3)]
    def verify(cap,lim,m=0,fix=(),odd=()):
        assert check(fixed+list(fix),cap,lim,(m,) if m else (),odd)<=lim
    for m in (75,126):
        verify(995,F('.71435')-F(1,m),m)
    assert F('.71435')-F('9.95')*F('.00085')<T
    verify(833,F('.71628')-F(1,75),75)
    verify(833,F('.71198')-F(1,75),75,[(84,5,3)])
    v0=F('.70827')
    base=[projection(*t,(),odd72=True) for t,H in cases([-1])]
    assert min(base)>v0
    verify(833,v0,126)
    verify(995,T,odd=(126,))
    for m,hs in [(96,(1,3)),(100,(0,2))]:
        for h in hs:
            verify(995,T,fix=[(m,1 if m==96 else 2,h)])
    results=[]
    for t,H in cases([0,2]):
        lo=projection(*t,(90,96,100,105,126),624,odd72=True)
        up=F('.71628')-F('8.33')*H-(F('.0043') if t[-1]==3 else 0)
        results.append((lo-up,t))
    gap,t=min(results)
    print(len(base),float(min(base)),len(results),float(gap),t)
    assert gap>F('.0008')

if __name__=='__main__':
    main()
