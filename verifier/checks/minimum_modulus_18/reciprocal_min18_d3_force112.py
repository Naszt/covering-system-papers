"""D3: rule out missing 112 with the joint88 prefix tail."""
from reciprocal_min18_d3_normal216 import boost,cap,calc
from reciprocal_min18_d3_normal224 import extra,strong
from reciprocal_min18_d3_normal import F,p,pairs,weak,targets,pos,proj,permutations
from reciprocal_min18_odd30_twenty_two import TAIL_ERR,beta

gain=F('.00465')
def missing112():
    assert TAIL_ERR-F('.002097751')>=gain*(1-beta)
    def val(x,omit,t={},ab=None,y=None):
        inc=(64,)+targets+tuple(m for m in extra if m not in omit)+((224,) if y else ())
        loc={**weak,108:(2,0),64:(32,x)}
        if x==15 or y:loc[80]=(4,1)
        if y:loc[224]=(32,y)
        return gain+min(proj(0,a,b,inc,loc,{**pos,108:0,**t}) for a,b in (ab or permutations(range(3),2)))
    cap((112,),'.733101')
    cap((112,45),'.72521')
    cap((112,75),'.72837')
    cap((112,105),'.72854')
    cap((112,80),'.72061')
    for x in (15,23):
        assert val(x,(45,75,105))>F('.72718')
        assert val(x,(75,105))>F('.72849')
        assert F('.72521')+F(1,45)-p*(F(1,1440)+F(1,2880)+F(1,720))<F('.72849')
        assert val(x,(75,105),{45:1},pairs)>F('.72942')
        assert F('.72837')+F(1,75)-p*(F(1,2400)+F(1,4800)+F(1,1050)+F(1,1200))<F('.72942')
        assert F('.72854')+F(1,105)-p*(F(1,3360)+F(1,6720)+F(1,1680))<F('.72942')
        assert val(x,(),{45:1,75:1},pairs)>F('.73039')
    v=F('.73039')
    assert F('.72061')+F(1,80)-p/1200<v
    for m in sorted(strong):cap((112,m),F('.733101')-F(1,m))
    assert F('.733101')-p/2600<v
    for m,z in [(80,'.71831'),(128,'.72815'),(448,'.72966')]:cap((112,224,m),z)
    assert F('.71831')+F(1,80)-p/2240<v
    cap((112,224),'.73081')
    for x,y in [(15,None),(23,None),(15,23),(15,31),(23,15)]:
        loc={64:(64,x),96:(2,1)}
        if y:loc[224]=(32,y)
        z=min(calc(0,a,b,bool(y),without112=loc) for a,b in pairs)+gain-boost
        print(x,y,float(z),flush=True)
        if not y:
            assert z>F('.73081')
            continue
        assert z>F('.733101')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    missing112()
