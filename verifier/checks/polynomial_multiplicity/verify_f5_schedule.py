from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify_f5_fine_split import prime,calc
batches=[
 [(5,0)],
 [(1,16667),(7,25000),(2,33333)],
 [(13,25806),(13,29032),(3,32258),(11,38710)],
 [(64,30769),(1,32051),(14,34615),(1,35897),(9,38462),(61,41026)],
 [(413,36876),(1,37900),(1,38925),(75,40973),(7,41997),(4,43022),(17,46095),(106,50000)],
 [(1509,39324),(23,40963),(2,41782),(2,42601),(1,43421),(696,44240),(1,45059),(28,45878),(1,46697),(317,49155)],
 [(2484,41944),(1,41996),(69,43254),(3,43255),(204,44565),(3,44566),(17,45876),(8379,47187)],
 [(779,47186),(104,47187),(19,47188),(4,47197),(15,48237),(4,48249),(47825,50000)]]
def analytic():
    for e,row in enumerate(batches,1):
        assert sum(n for n,t in row)==prime(5,e)
    inp = ''.join(f"{5**e} {n} {t}\n" for e,row in enumerate(batches,1) for n,t in row)
    with TemporaryDirectory() as folder:
        exe = Path(folder)/'f5_rank.exe'
        src = Path(__file__).with_name('f5_rank_knots.cpp')
        subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
        trace = subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True).stdout
    front = int(trace.splitlines()[-1].split()[3])
    back = calc(5,batches+[[(prime(5,e),45000)] for e in range(9,15)],8)
    print(front,float(back),float(F(front,10**11)+back))
    assert front==303062445096
    assert back<=F(167439,10**9)
    assert F(front,10**11)+back<=F(3030792,10**6)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

if __name__=="__main__":
    analytic()
