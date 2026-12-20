"""Exclude 45 at C by the 42 intersection and refined ternary levels."""
from reciprocal_min18_case30_start import check_branch,pr,line,F
rows=(40,45,48,50,54,70,72,80,84,96,100)
def charge(k,limit,fix=(),second=0,odd=None,hit84=False):
    z=F(limit)-F(1,45)+F(k,100)*(F(1,630)+F(int(hit84),1260))
    check_branch(k,'case30',z,45,fix,odd,second)

def start():
    for n in (50,54,70):charge(907,'.71509',second=n)
    for n,i in [(48,1),(72,1),(80,2),(84,5),(96,1),(100,2)]:
        charge(907,'.71509',[(n,i,-1)])
        if i==1 or i==5:
            charge(907,'.71509',[(n,i,1)])
            if n not in (84,96):charge(907,'.71509',[(n,i,3)])
    charge(907,'.71509',odd=(1,54))
    charge(907,'.71509',[(84,5,3),(96,1,3)])
    charge(907,'.71509',[(96,1,3)],hit84=True)

def trit():
    fix=[(84,5,2),(48,1,0)]
    def high(k,v,n=0,fx=(),odd=None,d=2,both=False):
        check_branch(k,'case30',F(v),n,fx,odd,level=d,both=both)
    high(907,'.71509',both=True)
    high(849,'.71890',fx=[(84,5,3)])
    high(907,'.71509',fx=fix+[(96,1,3)])
    for n in (108,162):high(907,'.71509',n,fix)
    for h in (1,3):high(907,'.71509',fx=fix+[(108,1,h)])
    high(907,'.71509',fx=fix,odd=(1,162))
    high(849,'.71744',d=3)
    charge(849,'.72221',[(84,5,3)])
    charge(849,'.71969',hit84=True)

def project():
    for s,q in [(0,1),(0,3),(1,2),(1,3)]:
        h={};t={45:2,48:1,54:0,96:1};d={}
        if q==3:h[84]=3
        else:t[84]=q
        if s==1 or q==1:
            h.update({48:4,96:12})
            d.update({48:16,96:16})
            t[72]=0
            if q==1:h[84]=2
        vv=[]
        for a in range(3):
            r=pr(a,2 if s else None,s,rows,h,t,(40,50,70,80,100),(48,54,72,96)+(() if q==3 else (84,)),d)
            v,k=line(r)
            assert k>F('7.49')
            vv.append(v)
        print(s,q,float(min(vv)),flush=True)
        assert min(vv)>F({(0,1):'.72131',(0,3):'.72083',(1,2):'.72205',(1,3):'.72392'}[s,q])

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    start()
    trit()
    project()
