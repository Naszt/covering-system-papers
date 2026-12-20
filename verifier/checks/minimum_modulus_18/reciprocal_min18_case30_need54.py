"""case30: force 54 and hence 36 at B. Requires 45 at A."""
from reciprocal_min18_case30_start import check_branch,pr,line,F

def run():
    def test(k,v,fix=(),second=0,odd=None,both=False,clean=False):
        check_branch(k,'case30',F(v),54,fix,odd,second,both=both,clean=clean)
    for a in range(3):
        v,k=line(pr(a,extra=(40,45),odd=(40,),tr={45:0}))
        print('before',a,float(v),float(k),flush=True)
        assert v>F('.71587') and k>F('7.92')
    check_branch(907,'case30',F('.71509'),force_odd_b=(1,54))
    for n in (50,70):test(907,'.71509',second=n)
    for n in (48,72,80,84,96,100):
        i=1 if n in (48,72,96) else 5 if n==84 else 2
        test(907,'.71509',[(n,i,-1)])
    for n in (48,72):
        for h in (1,3):test(907,'.71509',[(n,1,h)])
    test(907,'.71509',[(84,5,1)])
    assert F(1,9)+F(1,45)>F(1)/F('8.56')
    assert F(1,15)+F(1,25)+F(1,45)>F(1)/F('8.56')
    test(892,'.71587',clean=True,both=True)
    test(892,'.71587',second=162,clean=True)
    test(892,'.71587',odd=(1,162),clean=True)
    test(856,'.71720',[(84,5,3)],clean=True)
    for a in range(3):
        v,k=line(pr(a,extra=(40,45,48,50,70,72,80,84,96,100),hx={84:3},
                    tr={45:0,48:1},odd=(40,50,70,80,100),even=(48,72)))
        print('odd 84',a,float(v),float(k),flush=True)
        assert v>F('.71955') and k>F('7.56')

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
