from reciprocal_min18_even_dual import *
from itertools import combinations
from math import lcm
def light(more,odd,even):
 rows=[18,20,24,30,36,40,48,54,60,72,80]+list(more)
 bin={m:1 for m in rows}
 bin.update({18:2,20:4,24:8,30:2,36:2,40:2,54:2,80:2})
 for m in (*odd,*even):bin[m]=2
 a={18:0,24:1,30:2,54:0}
 tri={m:3 if m in a else 1 for m in rows}
 rows2=[(m,int(m in [20,40,80] or m in odd),a.get(m,0)) for m in rows]
 return profile(rows2,[(x,y,lcm(x,y)) for x,y in combinations(rows,2) if lcm(x,y)>9*max(x,y) and not (min(bin[x],bin[y])>=2 and ((x in (20,40,80,*odd))!=(y in (20,40,80,*odd))))],bin,tri)

from reciprocal_min18_need36 import check_branch

def main():
    for more,odd,cap,limit,force in [
        ((),(),995,'.71018',(80,)),
        ((),(),986,'.71107',(45,84)),
        ((45,84),(),979,'.71189',(70,90)),
        ((45,84,70,90),(70,),972,'.71262',(100,))]:
        if cap!=995:
            v,k=line(light(more,odd,()),old=True)
            print(more,float(v),float(k),flush=True)
            assert v>F(limit) and k>F(cap-100,100)
        for m in force:
            check_branch(cap,'42_D_miss42',F(limit),omit=m,fix_extra=[(28,4,-1)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
