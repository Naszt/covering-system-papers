"""Use only four known residues mod 5 when deleting 105."""
from reciprocal_min18_d3_normal216 import cap,calc,boost
from reciprocal_min18_d3_normal224 import strong
from reciprocal_min18_d3_normal import F,p,pairs
from reciprocal_min18_d3_force112 import gain

def run():
    v=F('.73113')
    cap((105,),'.733126')
    for m in (75,128,224):cap((105,m),v)
    assert F(1,1050)+F(1,1200)>1/(75*p)
    cap((105,80),'.725')
    assert F('.725')+F(1,80)-p/1200<v
    for m in sorted(strong):cap((105,m),F('.73433')-F(1,m))
    assert F('.73433')-p/2600<v
    for a,b in pairs:
        r=calc(105,a,b,True,take128=True)+gain-boost
        print(a,b,float(r),flush=True)
        assert r>F('.73361')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
