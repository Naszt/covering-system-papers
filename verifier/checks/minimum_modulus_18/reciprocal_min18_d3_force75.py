"""Force 75 using the fifth position contributed by 100 modulo 5."""
from reciprocal_min18_d3_normal216 import cap,calc,boost
from reciprocal_min18_d3_normal224 import strong,extra
from reciprocal_min18_d3_normal import F,p,pairs,targets,full,pos,proj
from reciprocal_min18_d3_force112 import gain

def run():
    v=F('.73113')
    cap((75,),'.733944')
    cap((75,105),'.72938')
    assert F('.72938')+F(1,105)-p*(F(1,3360)+F(1,6720)+F(1,1680))<v
    cap((75,128),'.73042')
    inc=(64,112,128)+targets+tuple(m for m in extra if m!=75)
    loc={**full,108:(2,0),128:(32,23)}
    tr={**pos,45:1,105:1,108:0}
    r=gain+min(proj(0,a,b,inc,loc,tr) for a,b in pairs)
    print('pre',float(r),flush=True)
    cap((75,224),'.73116')
    assert r>F('.73116')
    loc[224]=(32,15)
    r=gain+min(proj(0,a,b,inc+(224,),loc,tr) for a,b in pairs)
    print('all',float(r),flush=True)
    assert r>F('.73200')
    for m in sorted(strong|{100}):cap((75,m),F('.73519')-F(1,m))
    assert F('.73519')-p/2600<r
    cap((75,80),'.72145')
    assert F('.72145')+F(1,80)-p/1200<r
    for a,b in pairs:
        z=calc(75,a,b,True,take128=True)+gain-boost
        print(a,b,float(z),flush=True)
        assert z>F('.733944')
def position():
    from reciprocal_min18_d3_normal224 import extra
    assert F(1,1050)+F(1,1200)>1/(75*p)
    inc=(64,112)+targets+extra
    loc={**full,108:(2,0)}
    tr={**pos,45:1,75:1,108:0}
    def both(c,a,b):
        return gain+proj(0,a,b,inc,loc,{**tr,105:c})
    assert both(2,0,2)>F('.73242')
    h=F(1,3360)+F(1,6720)+F(1,1680)
    for m,q in [(128,'.72985'),(256,'.73149')]:
        cap((105,m),q)
        assert F(q)+F(1,105)-p*h<F('.73242')
        h+=F(1,105*m)
    assert h>1/(105*p)
    assert min(both(1,a,b) for a,b in pairs)>F('.73195')

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
    position()
