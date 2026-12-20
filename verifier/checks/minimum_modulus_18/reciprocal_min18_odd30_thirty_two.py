"""After rigid84: projection and restoration checks through 210."""
from reciprocal_min18_odd30_twenty_two import F, check, projection, lcm

def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    q=F(61,84)
    p=F('8.33')
    u=q-p/3150
    def verify(lim,missing=(75,),fixed=(),odd=()):
        assert check(list(fixed),833,lim,missing,odd)<=lim
    t=(0,0,0,2,0,2,1)
    base=(90,96,100,105,120,126)
    v=projection(*t,base)
    assert v>F('.71637')
    verify(q-F(1,75))
    verify(q-F(1,75)-F(1,105),(75,105))
    for h in (1,3):
        verify(F('.7188')-F(1,75),fixed=[(96,1,h)])
    assert F('.7188')-p/3150<v
    verify(q-F(1,100)-F(1,75),(75,100))
    assert u-p/900<v
    hits=F(1,2400)+F(1,3360)+F(1,3150)-F(1,lcm(75,96,126))
    vc=projection(*t,base,624,False,3)
    assert vc>q-p*hits
    v0=projection(*t,base,624,True)
    assert v0>F('.71807') and q-v0<p/756
    first=(140,144,150,160,162,168,180)
    later=(192,200,210)
    for m in base[:-1]+first+later:
        verify(q-F(1,75)-F(1,m),(75,m))
    assert u-v0<min(F(1,180),p/1520)
    v1=projection(*t,base+first,1520,True,4)
    assert v1>F('.71876') and u-v1<F(1,200)
    for h in (0,2):
        verify(F('.71876')+p/3150-F(1,75),fixed=[(200,2,h)])
    v2=projection(*t,base+first+later[:2],1520,True,4)
    assert v2>F('.718847') and u-v2<F(1,210)
    for h in (1,3):
        verify(F('.7187')+p/3150-F(1,75),fixed=[(144,1,h)])
    verify(F('.7187')+p/3150-F(1,75),odd=(162,))
    print('Base, C, 22, 29, 31, upper:',*(float(x) for x in (v,vc,v0,v1,v2,u)))

if __name__=='__main__':
    main()
