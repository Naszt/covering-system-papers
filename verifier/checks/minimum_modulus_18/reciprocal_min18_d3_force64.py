"""The full 27-row projection forces 64. Uses the exact Q-support tail."""
from reciprocal_min18_d3_normal216 import boost,cap,calc
from reciprocal_min18_d3_normal224 import extra, strong
from reciprocal_min18_d3_normal import F,p,pairs

def missing64():
    from reciprocal_min18_d3_normal import full,targets,pos,proj,permutations
    loc={**full,96:(2,1),108:(2,0)}
    def val(omit,t={},ab=None):
        inc=(112,)+targets+tuple(x for x in extra if x not in omit)
        return boost+min(proj(0,a,b,inc,loc,{**pos,108:0,**t}) for a,b in (ab or permutations(range(3),2)))
    cap((64,),'.73237')
    assert val((45,75,105))>F('.72684')
    cap((64,45),'.72324')
    assert F('.72324')+F(1,45)-p*(F(1,1440)+F(1,5040)+F(1,720))<F('.72684')
    assert val((75,105),{45:1},pairs)>F('.72887')
    cap((64,75),'.72689')
    cap((64,105),'.72657')
    assert F('.72689')+F(1,75)-p*(F(1,2400)+F(1,8400)+F(1,1050)+F(1,1200))<F('.72887')
    assert F('.72657')+F(1,105)-p*(F(1,3360)+F(1,1680))<F('.72887')
    v=F('.72966')
    assert val((),{45:1,75:1},pairs)>v
    cap((64,80),'.720')
    assert F('.720')+F(1,80)-p/1200<v
    for m in sorted(strong):
        cap((64,m),F('.73285')-F(1,m))
    assert F('.73285')-p/2600<v
    for take in (False,True):
        r=min(calc(0,a,b,False,no64=True,take128=take) for a,b in pairs)
        print(take,float(r),flush=True)
        if not take:
            cap((64,128),'.72971')
            assert r>F('.73194')
        else:assert r>F('.73263')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    missing64()
