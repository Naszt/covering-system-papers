"""Product-tree packing at minimum 18. A terminal *i denotes the words 0^n i, n >= 0."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

primes=(2,3,5,7)
def boxes():
    # Pure 3 and mixed 3,7 on the even side.
    yield '0','0*1','',''
    yield '00*1','1','',''
    yield '01','1*1','',''
    yield '01*1','1*2','',''
    for i,(a,b) in enumerate(product(('0','0*1'),('2','2*1')),1):
        yield a,b,'','*'+str(i)
    # Shared odd rows.
    yield '','0*2','1',''
    yield '','0*2','2*3',''
    # Pure 5 on the odd side.
    yield '1*1','','0',''
    yield '1','','4*1',''
    yield '1*1','','4*2',''
    # Mixed 3,5 on the odd side.
    yield '1','1','1',''
    yield '1*1','2','1',''
    yield '1','0*1','1',''
    yield '1*1','1*1','2',''
    for i,a in enumerate(('1','1*1')):
        yield a,str(2*i),'2*1',''
        yield a,'0*'+str(i+1),'2*2',''
    # The 7 colours are shared by 5,7 and 3,5,7 rows.
    for c in ('3','4*3'):
        yield '1','',c,'*1'
        yield '1*1','',c,'*2'
        yield '','2',c,'*5'
        yield '','2*1',c,'*6'
        for a,d in (('1','*3'),('1*1','*4')):
            yield a,'0',c,d
            yield a,'1*1',c,d

def words(code,limit):
    if '*' not in code:return [code] if len(code)<=limit else []
    return [code.replace('*','0'*i) for i in range(limit+2-len(code))]

def mass(code,p,limit=None):
    if limit is not None:return sum(F(1,p**len(w)) for w in words(code,limit))
    if '*' not in code:return F(1,p**len(code))
    return F(1,p**(len(code)-2)*(p-1))

def disjoint(a,b):
    # One more digit than the longer fixed prefix suffices to decide compatibility.
    n=max(len(a.split('*')[0]),len(b.split('*')[0]))+1
    return all(not(x.startswith(y) or y.startswith(x)) for x,y in product(words(a,n),words(b,n)))

def lengths(a,b):
    return max(len(a.replace('*','')),len(b.replace('*','')))<=min(
        len(v) if '*' not in v else float('inf') for v in (a,b))

def residues(limit):
    """Yield actual (residue, modulus) pairs using exponents at most limit."""
    for row in boxes():
        for w in product(*(words(s,limit) for s in row)):
            a,m=0,1
            for p,s in zip(primes,w):
                if s:
                    u=p**len(s)
                    a+=m*((int(s[::-1],p)-a)*pow(m,-1,u)%u)
                    m*=u
            yield a,m

def check():
    data=list(boxes())
    for row in data:
        for p,s in zip(primes,row):
            assert '*' not in s or (s.count('*')==1 and s[-2]=='*' and s[-1]!='0')
            assert all(int(x)<p for x in s.replace('*',''))
    for r,t in combinations(data,2):
        assert not all(lengths(x,y) for x,y in zip(r,t)),(r,t)
        assert any(disjoint(x,y) for x,y in zip(r,t)),(r,t)
    assert min(prod(p**len(s.replace('*','')) for p,s in zip(primes,row)) for row in data)==18
    for n in (6,10,None):
        v=sum(prod(mass(s,p,n) for p,s in zip(primes,row)) for row in data)
        print(len(data),n,v,float(v))
        if n==6:
            rows=list(residues(n))
            print('finite rows',len(rows))
            assert len({m for a,m in rows})==len(rows)
            assert all(0<=a<m for a,m in rows)
            assert sum(F(1,m) for a,m in rows)==v>F(706,1000)
            from math import gcd
            assert all((a-b)%gcd(m,k) for (a,m),(b,k) in combinations(rows,2))
        if n is None:assert v==F(11,15)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check()
