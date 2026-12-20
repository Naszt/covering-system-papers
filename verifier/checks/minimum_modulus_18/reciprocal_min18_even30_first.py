"""Even 24 and even 30; uses extended V8.95 and mixed projection."""
from reciprocal_min18_need36 import check_branch,F
from reciprocal_min18_even_dual import profile,line

def check():
    tag='42_D_miss42'
    missing=[(28,4,-1)]
    check_branch(995,tag,F('.71018'),fix_extra=missing,force_odd_b=(1,54))
    for n in (40,48,54,60,72):
        check_branch(995,tag,F('.71018'),omit=n,fix_extra=missing)
        print('without 28',n,flush=True)
    rows=[(18,0,0),(20,1,0),(24,0,1),(28,3,0),(30,0,2),(36,0,0)]
    v,k=line(profile(rows,(),{36:2},{36:1}))
    assert v>F('.71839') and k>F('7.80')
    with28=[(28,4,3)]
    for n in (40,48):
        check_branch(880,tag,F('.71839'),omit=n,fix_extra=with28)
        print('with 28',n,flush=True)
    check_branch(880,tag,F('.71839'),fix_extra=with28+[(40,2,2)])

    check_branch(880,tag,F('.71839'),omit=54,fix_extra=with28+[(56,4,-1)])
    check_branch(866,tag,F('.71995'),omit=54,fix_extra=with28)
    rows.extend([(40,1,0),(48,0,1),(56,3,0)])
    v,k=line(profile(rows,(),{36:2,48:2,56:4},{36:1}))
    print('with 56',float(v),float(k),flush=True)
    assert v>F('.72001') and k>F('7.66')
    assert F(1,540)+F(1,756)>1/(54*F('8.66'))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check()
