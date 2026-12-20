"""Additional mod-9 possibility for section 2 of case30: 36 and 72 both at B."""
from reciprocal_min18_case30_45C import rows,pr,line,F

def check():
    for q in (2,3):
        h={48:4,96:12,72:2}
        t={45:2,48:1,54:0,96:1,72:1}
        if q==3:h[84]=3
        else:t[84]=2
        for a in range(3):
            r=pr(a,2,1,rows,h,t,(40,50,70,80,100),(48,54,72,96)+(() if q==3 else (84,)),{48:16,96:16})
            v,k=line(r)
            assert k>F('7.49') and v>F('.72205' if q==2 else '.72392')
            print(q,a,float(v),float(k))

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check()
