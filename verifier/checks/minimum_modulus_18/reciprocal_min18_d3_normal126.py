"""D3 normal branch after the simultaneous 64/112 deletion is ruled out."""
from reciprocal_min18_d3_normal224 import extra, strong, low
from reciprocal_min18_d3_normal import *

def case(n,j):
    ms=(j,n)
    missing=() if j==224 else (j,)
    known=F('.72379' if j==224 else '.72083')
    q={64:'.732370',112:'.733101',224:'.735396'}[j]
    upper=F(q)-F(1,n)
    test(upper,ms)
    rows=tuple(m for m in extra if m!=n)
    for m in rows:test(known,ms+(m,))
    for m in (126,162):
        if m!=n:test(known,ms,odd=(m,))
    def val(t={},ab=None):
        return min(low(rows,missing,t=t,ab=ab,alt=a) for a in range(1+(j==112)))
    v=val()
    print(n,j,float(v),float(upper),flush=True)
    if v>upper:return
    for m,u,x in [(45,'.72039' if j==224 else '.71727',F(1,720)),(75,'.72322' if j==224 else '.72043',F(1,1050)+F(1,1200))]:
        test(u,ms+(m,))
        h=sum(F(1,lcm(m,k)) for k in (32,64,112) if k!=j)
        assert F(u)+F(1,m)-p*(h+x)<v
    t={45:1,75:1}
    r=val(t,pairs)
    print('B',float(r),flush=True)
    if r>upper:return
    assert n==126
    test('.717',ms+(80,))
    assert F('.717')+F(1,80)-p/1200<r
    if j==112:
        test('.72288',ms+(224,))
        assert r>F('.72288')
        # 224 present and 64 present; 80 must occupy 1 mod 4.
        for x,y in [(15,23),(15,31),(23,15)]:
            loc={**weak,64:(32,x),224:(32,y),80:(4,1)}
            assert min(proj(0,a,b,targets+(64,224)+rows,loc,{**pos,**t}) for a,b in pairs)>upper
        return
    assert j==224 and r>F('.72632')
    guard=strong-{n}
    for m in guard:test(F('.72940')-F(1,m),ms+(m,))
    assert F('.72940')-p/2600<r
    test('.72290',ms+(105,))
    assert F('.72290')+F(1,105)-p*(F(1,3360)+F(1,6720)+F(1,1680))<r
    loc={**full,40:(8,1),80:(8,5),72:(2,0),108:(2,0)}
    tr={**pos,**t,105:1,72:0,108:0}
    for a,b in pairs:
        z=deep(0,a,b,(32,54,60,64,112)+targets+rows,loc,tr,guard)
        print('deep',float(z),flush=True)
        assert z>upper

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for n in (126,120,108):
        for j in (224,112,64):case(n,j)
