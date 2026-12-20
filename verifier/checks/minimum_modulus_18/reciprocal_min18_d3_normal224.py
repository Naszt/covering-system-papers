"""D3 normal branch: restrictions on 224, invoking the §8 projections."""
from reciprocal_min18_d3_normal import *

def low(extra=(),ms=(),t={},ab=None,alt=False):
    more=tuple(m for m in (64,112) if m not in ms)
    loc=dict(full)
    if 112 in ms and not alt:loc[80]=(2,1)
    if alt:loc[64]=(32,15)
    if ms:loc[96]=(2,1)
    return min(proj(0,a,b,targets+more+extra,loc,{**pos,**t}) for a,b in (ab or permutations(range(3),2)))

gain=F('.00793')
def both(u,ms=()):
    u=F(u)
    # Mod 4 positions 0 and 2 are symmetric in this capacity relaxation.
    test(u,ms,[(224,4,0)])
    test(u+gain,ms+(224,))

short=(45,105,108,120,126,144,162)
extra=short+(75,168,180,192,210,216)
strong={72,84,90,96,108,120,126,144,162,168,180,192,210,216}

def absent():
    assert p/672-F(1,224)>gain
    both('.72083',(64,112))
    for ms,u in [((64,),'.72278'),((112,),'.72351')]:
        both(u,ms)
        for m in short:both('.72083',ms+(m,))
        for alt in range(1+int(ms==(112,))):
            r=low(short,ms,alt=alt)
            print(ms,alt,float(r),flush=True)
            assert r>F(u)

def present():
    both('.728095')
    for m in extra:
        if m!=75:both('.72379',(m,))
    assert low(tuple(m for m in extra if m!=75))>F('.72558')
    both('.72436',(75,))
    v=F('.72594')
    assert low(extra)>v
    t={45:1,75:1}
    for m,u,x in [(45,'.72186',F(1,720)),(75,'.72436',F(1,1050)+F(1,1200))]:
        if m==45:both(u,(m,))
        h=sum(F(1,lcm(m,j)) for j in (32,64,112))
        assert F(u)+F(1,m)-p*(h+x)<v
    v=F('.72713')
    assert low(extra,t=t,ab=pairs)>v
    for m in sorted(strong):
        both(F('.72894')-F(1,m),(m,))
    assert F('.72894')-p/2600<v
    for m,u,x in [(80,'.71850',F(1,1200)),(105,'.72353',F(1,3360)+F(1,6720)+F(1,1680))]:
        both(u,(m,))
        assert F(u)+F(1,m)-p*x<v
    loc={**full,40:(8,1),80:(8,5),72:(2,0),108:(2,0)}
    tr={**pos,**t,105:1,72:0,108:0}
    for a,b in pairs:
        r=deep(0,a,b,(32,54,60,64,112)+targets+extra,loc,tr,strong)
        print(a,b,float(r),flush=True)
        assert r>F('.72925')

def overlaps():
    for ms,u,v in [((),'.73540','.72379'),((64,),'.73008','.72083'),((112,),'.73081','.72083')]:
        test(u,ms+(224,))
        assert F(u)+F(1,224)-p/448<F(v)

def triple():
    ms=(64,112,224)
    test('.725485',ms)
    for m in extra:test('.72086' if m==216 else '.72083',ms+(m,))
    assert low(tuple(m for m in extra if m!=216),ms)>F('.72086')
    assert low(extra,ms)>F('.72351')
    test('.72351',ms+(128,))
    for m,u,x in [(45,'.717',F(1,720)),(75,'.71852',F(1,1050)+F(1,1200))]:
        test(u,ms+(m,))
        assert F(u)+F(1,m)-p*(F(1,32*m)+x)<F('.72351')
    for j in (15,23):
        loc={**weak,128:(32,j),108:(2,0),72:(2,0)}
        tr={**pos,45:1,75:1,108:0,72:0}
        for a,b in pairs:
            r=proj(0,a,b,targets+extra+(128,),loc,tr)
            print(j,a,b,float(r),flush=True)
            assert r>F('.72551')

def parity():
    for ms,u in [((64,112,224),'.71160'),((64,112),'.71390')]:
        test(u,ms+(72,))
        assert F(u)+F(1,72)-p/lcm(72,75)<F('.72348')
    for m,u in [(126,'.7185'),(162,'.71864')]:test(u,odd=(m,))
    assert F('.73540')+F(1,224)-p/224<F('.72083')

def double():
    ms=(64,112)
    test('.727780',ms)
    first=(45,108,120,126)
    for m in first:test('.72083',ms+(m,))
    assert low(first,ms)>F('.72260')
    for m in extra:
        if m not in first:test('.72260' if m<=192 else '.72348',ms+(m,))
    assert low(tuple(m for m in extra if m<=192),ms)>F('.72348')
    for m,u,x in [(45,'.717',F(1,720)),(75,'.72131',F(1,1050)+F(1,1200))]:
        test(u,ms+(m,))
        assert F(u)+F(1,m)-p*(F(1,32*m)+x)<F('.72348')
    v=F('.72517')
    assert low(extra,ms,t={45:1,75:1},ab=pairs)>v
    test(v,ms+(128,))
    for m in sorted(strong):
        test(F('.72836')-F(1,m),ms+(m,))
    assert F('.72836')-p/2600<v
    for m,u,x in [(80,'.719',F(1,1200)),(105,'.72198',F(1,3360)+F(1,13440)+F(1,1680))]:
        test(u,ms+(m,))
        assert F(u)+F(1,m)-p*x<v
    tr={**pos,45:1,75:1,105:1,72:0,108:0}
    for j,k in [(15,23),(15,31),(23,15)]:
        loc={**weak,40:(8,1),80:(8,5),128:(32,j),224:(32,k),72:(2,0),108:(2,0)}
        for a,b in pairs:
            r=deep(0,a,b,(32,54,60,128,224)+targets+extra,loc,tr,strong)
            print(j,k,a,b,float(r),flush=True)
            assert r>F('.72820')

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    double()
    parity()
    triple()
    absent()
    present()
    overlaps()
