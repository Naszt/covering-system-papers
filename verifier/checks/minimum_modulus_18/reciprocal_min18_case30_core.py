"""Odd 30: 36 at B, 45 and 54 at A. 84 absent, odd h3, or even C."""
from reciprocal_min18_case30_start import check_branch,pr,line,F

def lower(v,k,extra=(),hx={},tr={},odd=(),even=(),dep={},floors={}):
    vs=[]
    for a in range(3):
        l,c=line(pr(a,2,1,(40,45,54)+extra,hx,{45:0,54:0,**tr},(40,)+odd,(54,)+even,dep,floors=floors))
        vs.append(l)
        assert l>F(v) and c>F(k),(a,float(l),float(c))
    print(extra,float(min(vs)),flush=True)

def upper(h,k,v,m=0,fx=(),second=0,odd=None,clean=False):
    extra=[(36,1,2),(84,5,h)]+list(fx)
    check_branch(k,'case30',F(v),m,extra,odd,second,both=h in (0,2),clean=clean)

def force50():
    for h in (-1,0,2,3):
        upper(h,892,'.71587',odd=(2,50))
        upper(h,865,'.71885' if h==3 else '.71587',50)
    upper(3,892,'.71587',50,second=70)
    for m,i in [(80,2),(96,1),(100,2)]:
        upper(3,892,'.71587',50,[(m,i,-1)])
    lower('.71958','7.67',(70,80,84,96,100),hx={84:3},odd=(70,80,100))
    lower('.71818','7.81',(50,),odd=(50,))
    lower('.71970','7.65',(50,84),hx={84:3},odd=(50,))
    assert F('.71587')+F(1,50)-F('8.65')/450<F('.71818')
    assert F('.71885')+F(1,50)-F('8.65')/450<F('.71970')
    assert min(F(1,9)+F(1,45),F(1,15)+F(1,25)+F(1,45))>1/F('8.33')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    force50()
