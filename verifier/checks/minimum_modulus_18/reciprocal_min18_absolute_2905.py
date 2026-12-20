"""Absolute lower bound after the 36,72 correction. Uses both unresolved branches."""
from reciprocal_min18_case30_core import upper,pr,F,line
from reciprocal_min18_even30_with28 import profile28,upper as even_upper
from reciprocal_min18_even_dual import B_EXCESS
gain=B_EXCESS-F('.02905')
def threshold(v,k,u):
    assert F(v)+F(k)*gain>F(u)
def even():
    fx=[(36,1,2),(48,1,0),(72,1,2)]
    threshold('.72171','7.68','.7361')
    for m in [45,56,75,84,96]:even_upper(868,'.7361',m,fx,False)
    even_upper(833,'.74007',0,fx,False)
    for a in (0,2):
        v,k=line(profile28((45,56,72,75,84,96),{36:2,48:4,72:2,84:3,56:3,96:12},
                {36:1,72:1,45:a,75:2,96:1},depth={48:16,96:16}))
        print('even',a,float(v),float(k),flush=True)
        assert v>F('.72752') and k>F('7.33')
    threshold('.72752','7.33','.74007')
def odd():
    threshold('.71818','7.81','.72936')
    upper(-1,881,'.72936',clean=True)
    for h in [0,2,3]:
        for m in (48,70,72,80,96,100):
            upper(h,881,'.72936',m,clean=True)
        for m in [48,72,96]:
            for i in [1,3]:upper(h,881,'.72936',fx=[(m,1,i)],clean=True)
        z='.7364' if h==3 else '.73505'
        b='.72236' if h==3 else '.72095'
        upper(h,849,z,clean=True)
        for a in range(3):
            r=pr(a,2,1,(40,45,48,50,54,70,72,80,84,96,100),{48:4,72:2,84:h,96:12},
                 {45:0,54:0,48:1,72:1,96:1,**({84:2} if h!=3 else {})},
                 (40,50,70,80,100),(48,54,72,96),{48:16,96:16})
            v,k=line(r)
            print('odd',h,a,float(v),float(k),flush=True)
            assert v>F(b) and k>F('7.49')
        threshold(b,'7.49',z)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    assert gain==F('.001883078776')
    even()
    odd()
