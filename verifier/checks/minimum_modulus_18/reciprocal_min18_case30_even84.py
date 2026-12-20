"""Case30, even 84. Full odd mod-5 spectrum, then 105 and 108."""
from reciprocal_min18_case30_core import upper,pr,line,F

def verify(h):
    def cap(k,u,m=0,fx=()):
        upper(h,k,u,m,fx,clean=True)
    def project(ms,hx,tr,dp,fl,limits):
        for a in range(3):
            r=pr(a,2,1,(40,45,50,54,84)+ms,{84:h,**hx},{45:0,54:0,84:2,**tr},
                 (40,50)+tuple(m for m in ms if m in (70,80,100)),(54,),dp,floors=fl)
            v,k=line(r)
            z,l=limits[a] if isinstance(limits,list) else limits
            print(h,a,len(ms),float(v),float(k),flush=True)
            assert v>F(z) and k>F(l)
    for m in (48,72,80,96,100):
        for i in ((-1,1,3) if m%3==0 else (-1,)):
            cap(881,'.71818',70,[(m,1 if m%3==0 else 2,i)])
    def oddmass(ms):return sum(F(2,m) for m in (20,40,50)+ms)
    def floor(ms,z,l,q=F(3,14)):
        w=oddmass(ms)
        assert min(w,q)>=q and (w+q)/2>=F(l) and (w+F(1,5))/2>=F(z)
        return {18:F(1,5),9:F(z),6:q,3:F(l)}
    loc={48:4,72:2,96:12}
    tr={48:1,72:1,96:1}
    dp={48:16,96:16}
    project((48,72,80,96,100),loc,tr,dp,floor((80,100),'.217','.224'),('.72106','7.49'))
    cap(849,'.72056',70)
    cap(881,'.71818',48)
    cap(881,'.71818',fx=[(48,1,1)])
    project((48,),{48:3},{},{},{},('.72153','7.55'))
    cap(855,'.71990',fx=[(48,1,3)])
    f={5:F('.25'),10:F(1,7)}
    assert sum(F(1,m) for m in (18,24,36,42,48,54,84))+F(1,14)>f[5]
    project((48,70),{48:4},{48:1},{48:8},{**f,**floor((70,),'.209','.216')},('.72468','7.47'))
    for m in (72,80,96):cap(847,'.72468',m)
    for m in (72,96):cap(847,'.72468',fx=[(m,1,1)])
    rows=(48,70,72,80,96)
    g={**f,**floor((70,80),'.221','.228')}
    project(rows,{48:4},{48:1},{48:8},g,[('.72496','7.52'),('.72482','7.52'),('.72511','7.47')])
    cap(852,'.72479',100)
    cap(847,'.72488',100)
    project(rows,{48:4,72:3},{48:1},{48:8},g,('.72618','7.41'))
    cap(841,'.72618',fx=[(72,1,3)])
    rows+=(100,)
    for j in (12,3):
        x,y,d=(loc,tr,dp) if j==12 else ({**loc,96:3},{48:1,72:1},{48:16})
        lim=[('.72530','7.52'),('.72530','7.52'),('.72558','7.47')] if j==12 else ('.72595','7.38')
        project(rows,x,y,d,{**f,**floor((70,80,100),'.231','.238')},lim)
    for k,u in ((852,'.72527'),(847,'.72536'),(838,'.72552')):cap(k,u,105)
    for j in (12,3):
        x,y,d=(loc,tr,dp) if j==12 else ({**loc,96:3},{48:1,72:1},{48:16})
        project(rows+(105,),x,{**y,105:2},d,{**f,**floor((70,80,100),'.231','.253',F(17,70)),15:F(3,28)},('.72590','7.33'))
    cap(833,'.72587',108)
    cap(833,'.71291',45)
    assert F('.71291')+F(1,45)-F('8.33')/630<F('.72590')
    cap(833,'.73513')

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for h in (0,2):verify(h)
