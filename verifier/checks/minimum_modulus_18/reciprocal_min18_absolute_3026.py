"""Apply flexible second representatives at the original and reduced thresholds."""
from reciprocal_min18_flex_finite import line_flow,F,B_EXCESS
from reciprocal_min18_case30_start import pr,check_branch
from reciprocal_min18_even30_with28 import profile28,upper
gain=B_EXCESS-F('.03026')
cache={}
def certify(r,b,k,target=None,u=.269):
    key=(u,tuple(r.items()))
    if key not in cache:cache[key]=line_flow(r,u)
    v,l=cache[key]
    print(float(v),float(l),flush=True)
    assert v>F(b) and l>F(k)
    if target:assert F(b)+F(k)*gain>F(target)

def odd():
    f={18:F('.2'),9:F('.231'),6:F(17,70),3:F('.253'),15:F(3,28),5:F('.25'),10:F(1,7)}
    for h in (0,2):
        for a in (1,2):
            for j in (12,3):
                r=pr(a,2,1,(40,45,50,54,84,48,70,72,80,96,100,105,108),
                     {84:h,48:4,72:2,96:j},{45:0,54:0,84:2,48:1,72:1,105:2,**({96:1} if j==12 else {})},
                     (40,50,70,80,100),(54,),{48:16,**({96:16} if j==12 else {})},floors=f,by_modulus=True)
                certify(r,'.72909','7.46','.73334')
        fx=[(36,1,2),(84,5,h)]
        check_branch(833,'case30',F('.72909'),126,fx,both=True,clean=True)
        check_branch(833,'case30',F('.73334'),0,fx,both=True,clean=True,extra126=True)
def even():
    fx=[(36,1,2),(48,1,0),(72,1,2)]
    def cap(k,z,m=0,x=(),filled=False):
        upper(k,z,m,fx+list(x),filled)
    r=profile28((72,),{36:2,48:4,72:2},{36:1,72:1},depth={48:8},by_modulus=True)
    certify(r,'.72553','7.81','.72964')
    for m in (60,80):cap(881,'.72553',m)
    for j in (0,2):cap(881,'.72553',x=[(80,2,j)])
    for m in (56,96,100,105):cap(881,'.72553',m,[(84,5,-1)])
    for j in (0,2):cap(881,'.72553',84,[(100,2,j)])
    r=profile28((72,56,60,80,96,100,105),{36:2,48:4,72:2,56:3,96:12,80:1,100:1},
                {36:1,72:1,96:1,105:2},depth={48:16,96:16},by_modulus=True)
    certify(r,'.72850','7.47')
    cap(833,'.72816',84)
    for m in (56,84,96,105):cap(868,'.72964',m)
    h={36:2,48:4,72:2,84:3,56:3,96:12,80:1,100:1}
    t={36:1,72:1,96:1,105:2}
    d={48:16,96:16}
    def project(ms,z,k,target,ev=(),fl={},u=.269):
        certify(profile28(ms,h,t,even=ev,depth=d,floors=fl,by_modulus=True),z,k,target,u)
    ms=(72,56,84,96,105)
    project(ms,'.72891','7.48','.73360',u=.263)
    for m in (80,100,108,120,60,90,45,126):cap(847,'.73360',m)
    for m in (80,100):
        for j in (0,2):cap(847,'.73360',x=[(m,2,j)])
    cap(833,'.73360',filled=True)
    ms+=(80,100,108,120,60,90,45,126)
    t.update({45:2,126:0,75:2})
    project(ms,'.73233','7.37','.73725',(126,),{18:F(1,7),9:F('.22')})
    more=(75,112,144,162,168,180,192,210,216)
    for m in more:cap(833,'.73725',m)
    cap(833,'.72931',80)
    assert F('.72931')+F(1,80)-F('8.33')/1680<F('.73725')
    h.update({80:5,112:3})
    d[80]=8
    t[162]=0
    fl={18:F(1,7),9:F('.222'),40:F(1,21),6:F('.30'),3:F('.31'),15:F(1,7),20:F(1,21),5:F(1,21)}
    project(ms+more,'.73522','7.33','.74007',(126,144,162,192),fl)
    cap(833,'.74007')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    assert gain==F('.000673078776')
    odd()
    even()
