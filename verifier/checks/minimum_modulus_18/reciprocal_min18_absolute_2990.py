"""Uniform bound using the two surviving configurations from 2905."""
from reciprocal_min18_even30_with28 import profile28,upper,line,F
from reciprocal_min18_case30_start import check_branch
from reciprocal_min18_even_dual import B_EXCESS
gain=B_EXCESS-F('.02990')
def threshold(v,k,u):
    assert F(v)+F(k)*gain>F(u)
def odd():
    threshold('.72590','7.33','.73345')
    for h in (0,2):
        fx=[(36,1,2),(84,5,h)]
        for m in (126,0):
            check_branch(833,'case30',F('.73345'),m,fx,both=True,clean=True,extra126=not m)
def even():
    fx=[(36,1,2),(48,1,0),(72,1,2)]
    def cap(k,z,m=0,x=(),filled=False):
        upper(k,z,m,fx+list(x),filled)
    threshold('.72171','7.68','.72964')
    for m in (56,84,96,105):cap(868,'.72964',m)
    h={36:2,48:4,72:2,84:3,56:3,96:12,80:1,100:1}
    t={36:1,72:1,96:1,105:2}
    d={48:16,96:16}
    def project(ms,z,k,u,ev=(),fl={}):
        v,l=line(profile28(ms,h,t,even=ev,depth=d,floors=fl))
        print(len(ms),float(v),float(l),flush=True)
        assert v>F(z) and l>F(k)
        threshold(z,k,u)
    ms=(72,56,84,96,105)
    project(ms,'.72591','7.47','.73360')
    for m in (80,100,108,120,60,90,45,126):cap(847,'.73360',m)
    for m in (80,100):
        for j in (0,2):cap(847,'.73360',x=[(m,2,j)])
    cap(833,'.73360',filled=True)
    ms+=(80,100,108,120,60,90,45,126)
    t.update({45:2,126:0,75:2})
    project(ms,'.72968','7.33','.73725',(126,),{18:F(1,7),9:F('.19')})
    more=(75,112,144,162,168,180,192,210,216)
    for m in more:cap(833,'.73725',m)
    cap(833,'.72931',80)
    assert F('.72931')+F(1,80)-F('8.33')/1680<F('.73725')
    h.update({80:5,112:3})
    d[80]=8
    t[162]=0
    w=sum(F(2,m) for m in (20,28,40,56,80,100))
    c=sum(F(6 if m==30 else 3,m) for m in (30,45,75,105))
    assert w>F('.30') and (w+F(1,7))/2>F('.222') and (c+w)/2>F('.31')
    fl={18:F(1,7),9:F('.222'),40:F(1,21),6:F('.30'),3:F('.31'),15:F(1,7),20:F(1,21),5:F(1,21)}
    project(ms+more,'.73300','7.33','.74007',(126,144,162,192),fl)
    cap(833,'.74007')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    assert gain==F('.001033078776')
    odd()
    even()
