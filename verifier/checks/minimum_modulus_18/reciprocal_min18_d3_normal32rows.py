"""Positions and actual lower bound for all surviving D3 cases."""
from reciprocal_min18_d3_normal216 import cap,calc,boost
from reciprocal_min18_d3_normal import F,p,pairs
from reciprocal_min18_d3_force112 import gain

def run():
    v=F('.73195')
    cap((72,),'.723802')
    assert F('.723802')+F(1,72)-p*(F(1,1800)+F(1,2520))<v
    cap((80,),'.725191')
    assert F('.725191')+F(1,80)-p/1200<v
    h=F(1,3360)+F(1,6720)+F(1,1680)
    for m,q in [(128,'.72985'),(256,'.73149')]:
        cap((105,m),q)
        assert F(q)+F(1,105)-p*h<v
        h+=F(1,105*m)
    assert h>1/(105*p)
    for a,b in pairs:
        z=calc(0,a,b,False,ordinary=True)+gain-boost
        print(a,b,float(z),flush=True)
        assert z>F('.73413')
    cap((128,224),'.732736')
    for take,keep in [(False,True),(True,False),(True,True)]:
        z=min(calc(0,a,b,keep,take128=take,ordinary=True) for a,b in pairs)+gain-boost
        print(take,keep,float(z),flush=True)
        assert z>F('.73443')
    cap((),F(5948737,8064000))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
