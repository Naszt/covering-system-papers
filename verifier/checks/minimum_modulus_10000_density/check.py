"""Run in a conda environment with Python >=3.10 and a C++17 compiler with OpenMP."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import prod
import os, subprocess, tempfile
HERE=Path(__file__).resolve().parent
table=HERE/'deltas_final.txt'
if not __debug__:raise RuntimeError("Python assertions are required")
assert sha256(table.read_bytes()).hexdigest()=='95530198e14c8af8643975c94247f5de94d086d02cc26fdfd4ec0284a9594ea5'
with tempfile.TemporaryDirectory(prefix='rho_10000_') as tmp:
    for name in ('credit','finite','tail'):
        exe=Path(tmp)/(name+'.exe' if os.name=='nt' else name)
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-fopenmp',name+'.cpp','-o',str(exe)],cwd=HERE,check=True)
        subprocess.run([str(exe),table.name],cwd=HERE,check=True)
primes=(2,3,5,7,11,13,17,19,23,29,31)
def smooth(n):
    for p in primes:
        while n%p==0:n//=p
    return n==1
a=prod(F(p,p-1) for p in primes)-sum(F(1,n) for n in range(1,10000) if smooth(n))
m=F(357421770719183,256)
N=5761455
assert F(11,4)**15<N
assert 14*10**8+20<15*10**8
tail=m*F(32,27)/(15**3*N**2)
x=F(1044852317186925592,2**60)
y=F(2727973991011344,2**60)
g=F(318937797522550,10**15)
b=F(115,1000)
assert a<F('.189475148') and x<F('.906264922') and y<F('.002366141')
assert g>F('.31893779752') and tail<F('.000015')
bound=(1-(1-b)*a-x-y-tail+g)/b
assert bound>F('2.10962138')
print('initial, finite, middle, tail, credit:',*[float(z) for z in (a,x,y,tail,g)])
print('lower bound:',float(bound))
print('Verified strict bound F(10000) > 2.10962138')
