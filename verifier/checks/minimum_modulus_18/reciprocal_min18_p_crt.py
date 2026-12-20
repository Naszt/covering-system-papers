"""CRT checks for the branch without modulus 30, after the vertex bounds."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd

core=(18,20,24,28,36,40,42,48,54,56,60,70,72,80,84,90,96,100)
def reciprocal(rows):
    return sum(F(1,m) for m in rows)

def check():
    assert reciprocal(core)==F(63127,151200)
    # The classes of 84 depend on its parity. Only trits relevant to
    # unresolved pairs are needed. A,B,C trits have labels 0,1,2.
    for even in (False,True):
        binary={18:0,20:1,24:0,28:3,36:2,40:1,42:0,48:0,54:0,56:3,
                60:1,70:1,72:2,80:1,84:0 if even else 3,90:0,96:0,100:1}
        trit={18:0,54:0,90:0,24:1,36:1,48:1,72:1,96:1,42:2}
        if even:trit[84]=2
        for a,b in combinations(core,2):
            if a//gcd(a,b)<=9:continue
            d=gcd(4,a,b)
            if even and 84 in (a,b):d=gcd(2,a,b)
            if (binary[a]-binary[b])%d:continue
            assert trit[a]!=trit[b], (a,b)

    def need(n,q):
        assert F(4121,5760)+(1-F('9.95')*q)/n<=F('.7059'), (n,q)
    for n in (25,27,35,49,125):
        need(n,reciprocal(m for m in core if gcd(n,m)==1))
    for n in (32,64):
        need(n,min(2*reciprocal((18,54,90)),F(4,20),F(4,28)+F(2,70)))
    for n in (50,98):
        need(n,2*reciprocal((18,24,36,48,54,72,96)))
    need(98,2*reciprocal((20,40,60,80,100)))
    need(45,F(1,6))
    need(63,reciprocal((20,40,80,100))+F(1,10))
    need(75,reciprocal((28,56))+F(1,6))
    for n in (45,63,75):need(n,3*reciprocal((24,48,96)))
    def smooth(n):
        for p in (2,3,5,7):
            while n%p==0:n//=p
        return n==1
    assert set(n for n in range(18,101) if smooth(n))-set(core)=={
        21,25,27,30,32,35,45,49,50,63,64,75,81,98}
    print('core and disjointness checks passed')

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    check()
