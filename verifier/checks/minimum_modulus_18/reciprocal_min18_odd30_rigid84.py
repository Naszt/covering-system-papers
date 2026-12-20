"""Joint-plan projection and deletion checks for the even 84 result."""
from reciprocal_min18_odd30_twenty_two import F, check, projection, cand, lcm

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    v=F('.71489')
    p=F('8.33')
    q=F(61,84)
    base=(90,96,100,105,120)
    def cap(lim,missing=(),fix=(),coeff=833,odd=()):
        assert check(list(fix),coeff,lim,missing,odd)<=lim
    cap(F('.7059'),coeff=995,odd=(126,))
    def both(m):
        return p*(F(1,lcm(m,75))+F(1,lcm(m,105)))
    cap(q-F(1,75)-F(1,105),(75,105))
    assert max(q-both(m) for m in (36,48))<v
    v54=min(projection(*t,base) for t in cand() if t[2]==2)
    assert v54>q-both(54)
    print('54',float(v54),float(q-both(54)),flush=True)
    fix=((84,5,3),)
    s=q-F('.0043')
    cap(s-F(1,75)-F(1,105),(75,105),fix)
    assert max(q-both(72)-p/2100,s-both(72))<v
    v72=projection(0,0,0,2,2,2,1,base+(126,))
    assert v72>q-both(72)-p/3150
    cap(q-F(1,75)-F(1,45),(75,45))
    assert q-p*(F(1,2100)+F(1,1260)+F(1,3150))<v
    print('72',float(v72),flush=True)
    shapes=[(a,b,0,2,e,2,3) for a,b,e in [(0,0,0),(0,0,1),(0,2,0),(0,2,1),(1,0,0)]]
    v1=min(projection(*t,base+(126,)) for t in shapes)
    u=s-p/3150
    assert v1>F('.71677') and u-v1<min(F(1,280),p/2400)
    cap(s-F(1,75),(75,),fix)
    assert s-v1<p/1620
    # 75 also hits 126, disjoint from 84 by parity.
    assert u-p/2100<v1
    extras=base+(140,144,150,160,162,168,180,192,200,210,216,225,240,252,270,280)
    for m in extras:
        cap(s-F(1,75)-F(1,m),(75,m),fix)
    for h in (1,3):
        cap(F('.7179')-F(1,75),(75,),fix+((96,1,h),))
        cap(F('.71965')-F(1,75),(75,),fix+((168,5,h),))
    assert F('.7179')-p/3150<v1
    v2=min(projection(*t,extras+(126,),2400,stage=1) for t in shapes)
    assert v2>max(F('.71965')-p/3150,u-p/4200)
    v3=min(projection(*t,extras+(126,),2400,stage=2) for t in shapes if t[0]==0)
    print('84',float(v1),float(v2),float(v3),float(u),flush=True)
    assert v3>u

if __name__=='__main__':
    main()
