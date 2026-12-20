"""Delete 45 before any other deletion. Keep the 5-axis bounds disabled."""
from reciprocal_min18_d3_normal216 import cap,calc,boost
from reciprocal_min18_d3_normal224 import strong,extra
from reciprocal_min18_d3_normal import F,p,pairs,full,targets,pos,proj,permutations,lcm
from reciprocal_min18_d3_force112 import gain

def run():
    ms=tuple(m for m in extra if m not in (45,75,105))
    r=gain+min(proj(0,a,b,targets+ms+(64,112),{**full,108:(2,0)},{**pos,108:0}) for a,b in permutations(range(3),2))
    print('before',float(r),flush=True)
    v=F('.72946')
    assert r>v
    cap((45,),'.731446')
    for m in (128,224,75,105):cap((45,m),v)
    for m in strong:cap((45,m),F('.73265')-F(1,m))
    assert F('.73265')-p/2600<v
    # 75 cannot be C or meet 24 or 48.
    h=sum(F(1,lcm(75,m)) for m in (32,64,128,112,224))
    assert h+F(1,1050)>1/(75*p)
    assert h+F(1,1200)>1/(75*p)
    cap((45,105),'.72688')
    assert F('.72688')+F(1,105)-p*(F(1,3360)+F(1,6720)+F(1,1680))<v
    cap((45,80),'.722')
    assert F('.722')+F(1,80)-p/1200<v
    for a,b in pairs:
        z=calc(45,a,b,True,take128=True)+gain-boost
        print(a,b,float(z),flush=True)
        assert z>F('.73293')
    h=sum(F(1,lcm(45,m)) for m in (32,64,112))
    assert h+F(1,630)>1/(p*45)
    assert h+F(1,720)+F(1,lcm(45,224))>1/(p*45)
    cap((45,224),'.72833')
    assert F('.72833')+F(1,45)-p*(h+F(1,720))<v
    assert gain+min(proj(0,a,b,targets+ms+(45,64,112),{**full,108:(2,0)},{**pos,108:0,45:1}) for a,b in pairs)>F('.73113')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
