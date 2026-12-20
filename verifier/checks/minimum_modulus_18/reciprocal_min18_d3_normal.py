"""D3 IIb, 24 and 48 together mod 8. Certificates for six deletions."""
from reciprocal_min18_d3_exact_depth import F, p, lcm, proj, test
from reciprocal_min18_d3_no32_repair import proj as deep
from itertools import permutations

weak={32:(32,7),64:(32,23),80:(2,1),96:(2,1),100:(4,1),
      84:(2,0),90:(2,0),126:(2,0),162:(2,0)}
full={**weak,112:(16,15),80:(4,1),96:(8,3)}
pos={84:2,90:1,126:2,162:0}
targets=(72,80,84,90,96,100)
pairs=((0,2),(2,0))
U=F(5948737,8064000)

def solve(n):
    q=U-F(1,n)
    test(q,(n,))
    rows=tuple(m for m in targets if m!=n)+(108,)
    def val(rows,loc=weak,t={},ab=None):
        assert n not in rows and len(rows)==len(set(rows))
        tr={k:v for k,v in {**pos,**t}.items() if k in rows}
        return min(proj(0,a,b,rows,loc,tr) for a,b in (ab or permutations(range(3),2)))
    assert val(())>F('.7185')
    for m in rows:test('.7185',(n,m))
    for m in (90,126,162):
        if m!=n:test('.7185',(n,),odd=(m,))
    if n!=100:
        for h in (0,2):test('.7185',(n,),[(100,2,h)])
    v=F('.71982' if n<=84 else '.7203')
    assert val(rows)>v
    for m in (120,126):test(v,(n,m))
    rows+=(120,126)
    r=val(rows)
    assert r>F('.72054' if n<=84 else '.72048')
    if n<=84:
        test('.72054',(n,64))
        r=val(rows+(64,))
        assert r>F('.72154')
        for m in (112,45,144,162,105):test('.72154',(n,m))
    else:
        z=F('.72237')
        test(z,(n,64))
        for m in (45,112,144,162):test(v,(n,64,m))
        a=val(rows+(45,112,144,162),{**full,96:(2,1)})
        print(n,'without 64',float(a),flush=True)
        assert a>z
        for h in (0,2):test(v,(n,),[(64,0,h)])
        assert z+F(1,64)-p/320<v
        assert r>F('.71964' if n==90 else '.72081')
        test('.71964' if n==90 else '.72081',(n,144))
        assert val(rows+(64,144))>F('.72152')
        test('.72152',(n,45))
        test('.72152',(n,162))
        r=val(rows+(64,144,45,162))
        v=F('.72302' if n==90 else '.72343')
        assert r>v
        for m in (112,105):test(v,(n,m))
    rows+=(64,45,144,162,112,105)
    r=val(rows,full)
    print(n,'before 75',float(r),flush=True)
    assert r>F('.72395')
    test('.72395',(n,75))
    rows+=(75,)
    r=val(rows,full)
    print(n,'all',float(r),'vs',float(q),flush=True)
    if n<=80:
        assert r>q
        return
    assert r>F('.72517')
    def hit(m):
        return sum(F(1,lcm(m,k)) for k in (32,64,112))
    for m,u,x in [(45,'.72145',F(1,720)),(75,'.72395',F(1,1050)+F(1,1200))]:
        test(u,(n,m))
        assert F(u)+F(1,m)-p*(hit(m)+x)<r
    t={45:1,75:1}
    r=val(rows,full,t,pairs)
    print(n,'B',float(r),flush=True)
    if n<=90:
        assert r>q
        return
    v=F('.72688')
    assert r>v
    strong=set(rows)-{45,64,75,80,100,105,112}
    assert q-v<p/2600
    for m in strong:
        test(q-F(1,m),(n,m))
        assert q-F(1,m)<v
    for m,u,x in [(80,'.7185',F(1,1200)),(105,'.72313',F(1,3360)+F(1,6720)+F(1,1680))]:
        test(u,(n,m))
        assert F(u)+F(1,m)-p*x<v
    loc={**full,40:(8,1),80:(8,5),72:(2,0),108:(2,0)}
    tr={**pos,**t,105:1,72:0,108:0}
    for a,b in pairs:
        r=deep(0,a,b,(32,54,60)+rows,loc,tr,strong)
        print(n,a,b,float(r),flush=True)
        assert r>q

def positions():
    loc={**weak,90:(1,0)}
    def bound(more,fx,t):
        return min(proj(0,a,b,targets+more,fx,t) for a,b in permutations(range(3),2))
    assert bound((),{**loc,100:(1,0)},{84:2})>F('.72011')
    for h in (0,2):test('.72011',fix=[(100,2,h)])
    assert bound((),loc,{84:2})>F('.72030')
    test('.72172',odd=(90,))
    for m in (64,112):test('.72030',(m,),odd=(90,))
    assert bound((64,112),{**full,90:(2,1)},{84:2})>F('.72390')
    v=F('.72083')
    assert bound((),weak,pos)>v
    for m,i,z in [(64,0,'.73237'),(112,4,'.73311')]:
        for h in (0,2):test(v,fix=[(m,i,h)])
        test(z,(m,))
        assert F(z)+F(1,m)-p/(3*m)<v
    test(v,fix=[(64,0,1)])
    assert v+p/448-F(1,112)>F('.73049')
    test('.73049',(112,45))
    assert bound((64,45),{**full,64:(32,15),96:(2,1)},pos)>F('.72438')
    assert F('.73311')+F(1,112)-p/448<F('.72438')
    assert bound((64,112),full,pos)>F('.72379')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for n in reversed(targets):solve(n)
    positions()
