"""After odd84.endgame. No choice of odd 84 remains."""
from reciprocal_min18_case30_core import pr,line,F,check_branch
base=[(36,1,2),(40,2,1),(84,5,3),(80,2,1),(100,2,1)]
def cap(z,m=0,fx=(),even168=False):
    check_branch(833,'case30',F(z),m,base+list(fx),clean=True,extra126=True,even168=even168)

def main():
    cap('.71043',45)
    assert F('.71043')+F(1,45)-F('8.33')/1260<F('.72826')
    cap('.72826',90)
    for m,i in ((108,1),(144,1),(168,5)):
        cap('.72826',fx=[(m,i,3 if i==1 else 1)])
    p=F(1,15)+F(1,25)+F(1,35)
    f={5:F('.192'),10:F(1,7),18:F(6,35),9:F('.217'),6:F(23,105),3:F('.241'),
       20:F(1,21),40:F(1,21),12:p,24:p,48:p,15:F(2,21)}
    rows=(40,45,50,54,84,48,70,72,80,96,100,105,108,126,120,144,150,160,162,168,180,200,210,90)
    h={40:1,84:3,48:4,72:2,96:12,80:5,100:1,126:0,144:2,108:0,162:0,150:1}
    t={45:0,54:0,48:1,72:1,96:1,105:2,126:2,144:1,162:0}
    d={40:8,48:16,96:16,80:8,126:2,108:2,162:2,150:2}
    def test(b,j,z,extra=()):
        r=pr(3-b,2,1,rows+extra,{**h,168:j},{**t,84:b,**({168:2} if j!=3 else {})},
             (40,50,70,80,100),(54,),d,floors=f)
        v,k=line(r)
        print(b,j,len(extra),float(v),float(k),flush=True)
        assert v>F(z) and k>F('7.33')
    for j in (0,2,3):test(2,j,'.72994')
    cap('.72990',75)
    for j in (0,2):test(1,j,'.73039')
    cap('.73017',even168=True)
    test(1,3,'.73040')
    fx=[(168,5,3)]
    more=(216,225,240,252,270,288,300,320,324,336,360,378)
    for m in more:cap('.73040',m,fx)
    for m in (160,200):
        for j in (0,2,3):cap('.73040',fx=fx+[(m,2,j)])
    h.update({160:1,200:1})
    test(1,3,'.73065',more)
    cap('.73059',fx=fx)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
