"""Odd 84 after case30_need84. Keep 40 on h=1."""
from reciprocal_min18_case30_core import pr,line,F,check_branch

def cap(k,u,m=0,fx=(),more=False):
    fixed=[(36,1,2),(40,2,1),(84,5,3),*fx]
    check_branch(k,'case30',F(u),m,fixed,clean=True,extra126=more)

def project(v,k,ms,hx,tr,dp,f):
    for a in range(3):
        rows=(40,45,50,54,84)+ms
        r=pr(a,2,1,rows,{40:1,84:3,**hx},{45:0,54:0,**tr},
             (40,50)+tuple(m for m in ms if m in (70,80,100)),(54,),{40:8,**dp},floors=f)
        b,l=line(r)
        print(ms,a,float(b),float(l),flush=True)
        assert b>F(v) and l>F(k)

def main():
    assert F(1,10)+F(1,25)>1/F('8.49')
    cap(865,'.71970',48)
    cap(865,'.71970',fx=[(48,1,1)])
    project('.72226','7.50',(48,),{48:3},{},{},{})
    cap(850,'.72226',fx=[(48,1,3)])
    for m in (48,72,80,96,100):
        for j in ((-1,1,3) if m%3==0 else (-1,)):
            cap(865,'.71970',70,[(m,1 if m%3==0 else 2,j)])
    h={48:4,72:2,96:12}
    t={48:1,72:1,96:1}
    d={48:16,96:16}
    def floor9(ms,z):
        assert (F(1,7)+sum(F(2,n) for n in (20,40,50)+ms))/2>F(z)
        return {9:F(z),18:F(1,7)}
    project('.72261','7.49',(48,72,80,96,100),h,t,d,floor9((80,100),'.188'))
    cap(849,'.72140',70)
    f={5:F(1,14),10:F(1,7),20:F(1,21),**floor9((70,),'.180')}
    project('.72584','7.50',(48,70),{48:4},{48:1},{48:8},f)
    for m in (72,80,96,100):cap(850,'.72584',m)
    for m,j in ((72,1),(72,3),(96,1)):cap(850,'.72584',fx=[(m,1,j)])
    f.update(floor9((70,80,100),'.203'))
    rows=(48,70,72,80,96,100)
    project('.72651','7.49',rows,{48:4,72:2,96:3},{48:1,72:1},{48:8},f)
    cap(849,'.72651',126,[(96,1,3)])
    cap(849,'.72651',fx=[(96,1,3)],more=True)
    project('.72651','7.49',rows,h,t,d,f)
    for m in (105,108):cap(849,'.72651',m)


def endgame():
    f={5:F('.192'),10:F(1,7),18:F(6,35),9:F('.217'),6:F(6,35),3:F('.217'),20:F(1,21)}
    w=sum(F(2,n) for n in (20,40,50,70,80,100))
    assert (F(1,7)+sum(F(2,n) for n in (18,24,42)))/2>f[5]
    assert (w+F(6,35))/2>f[9]
    rows=(48,70,72,80,96,100,105,108)
    t={48:1,72:1,96:1,105:2}
    h={48:4,72:2,96:12,80:3}
    d={48:16,96:16}
    project('.72818','7.41',rows,h,t,d,f)
    cap(841,'.72781',126,[(80,2,3)])
    cap(841,'.72790',fx=[(80,2,3)],more=True)
    f[40]=F(1,21)
    h[80]=5
    d[80]=8
    for a in range(3):
        r=pr(a,2,1,(40,45,50,54,84)+rows,{40:1,84:3,**h},{45:0,54:0,**t},
             (40,50,70,80,100),(54,),{40:8,**d},floors=f)
        v,k=line(r)
        print('126',a,float(v),float(k),flush=True)
        if a<2:assert v>F('.72771') and k>F('7.50')
        else:assert v>F('.72785') and k>F('7.41')
    cap(850,'.72766',126,[(80,2,1)])
    cap(841,'.72781',126,[(80,2,1)])
    t[126]=2
    h[126]=0
    d[126]=2
    f.update({6:F(23,105),3:F('.241')})
    assert (w+f[6])/2>f[3]
    project('.72968','7.33',rows+(126,),{**h,100:3},t,d,f)
    cap(833,'.72902',fx=[(80,2,1),(100,2,3)],more=True)
    project('.72826','7.33',rows+(126,),{**h,100:1},t,d,f)
    for m in (120,144,150,160,162,168,180,200,210):
        cap(833,'.72826',m,[(80,2,1),(100,2,1)],True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
    endgame()
