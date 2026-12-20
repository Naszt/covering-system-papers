"""Case30 after force50. Exclude absence of 84 in the cleaned family."""
from reciprocal_min18_case30_core import upper,pr,line,F,check_branch

def project(odd96=False,c126=False):
    h={48:4,72:2,96:3 if odd96 else 12}
    t={45:0,48:1,54:0,72:1}
    dp={48:8} if odd96 else {48:16,96:16}
    if not odd96:t[96]=1
    rows=(40,45,48,50,54,70,72,80,96,100)
    floors={5:F(1,14),10:F(1,7),18:F(1,7),9:F('.20')}
    w=sum(F(2,m) for m in (20,40,50,70,80,100))
    assert (w+F(1,7))/2>=floors[9]
    if c126:
        rows+=(126,)
        t[126]=2
        floors.update({6:F(4,21),3:F('.226'),9:F('.203')})
        assert (w+F(4,21))/2>=floors[3] and (w+F(1,7))/2>=floors[9]
    for a in range(3):
        r=pr(a,2,1,rows,h,t,(40,50,70,80,100),(48,54,72,126),dp,floors=floors)
        v,k=line(r)
        print(odd96,c126,a,float(v),float(k),flush=True)
        assert k>F('7.49') and v>F('.72486' if c126 else '.72423')

def main():
    def cap(k,z,m=0,fx=()):
        upper(-1,k,z,m,fx,clean=True)
    for m in (48,70,72,80,96,100):cap(881,'.71818',m)
    for m,j in ((48,1),(48,3),(72,1),(72,3),(96,1)):
        cap(881,'.71818',fx=[(m,1,j)])
    project(True)
    cap(849,'.72423',fx=[(96,1,3)])
    project()
    cap(849,'.72423',126)
    project(c126=True)
    check_branch(849,'case30',F('.72462'),0,[(36,1,2),(84,5,-1)],clean=True,extra126=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
