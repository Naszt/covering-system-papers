from pathlib import Path
from fractions import Fraction as F
import json,sys,re,subprocess
here=Path(__file__).resolve().parent
def read_cost(path):
    terms={'0':(F(0),0,10**80),'1':(F(1),1,1)}
    axes={'0':set(),'1':set()}
    root=None
    for line in path.read_text(encoding='utf8').splitlines():
        name,v=line.removesuffix(';').split(' = ')
        if name=='cover':
            assert root is None
            root=terms[v]
            continue
        a=re.fullmatch(r'(\d+)(↑?)\(([^()]*)\)',v)
        if a:
            p=int(a[1]);w=p-bool(a[2]);kids=a[3].split(',')
            assert p>=2 and all(p%d for d in range(2,int(p**0.5)+1))
            assert len(kids)==w
        else:p=w=1;kids=v.split('+')
        c,n,m=zip(*(terms[k] for k in kids))
        key='$'+name.split()[1]
        assert key not in terms
        used=set.union(*(axes[i] for i in kids))
        if a and a[2]:
            assert p not in used
            used.add(p)
        axes[key]=used
        terms[key]=(sum(c)/w,sum(n),p*min(m))
    assert root is not None
    return root
def lean_cost():
    """Read the same sparse node table as the minimum-48 Lean proof."""
    lines=(here.parents[1]/'lean48/tree.dat').read_text().splitlines()
    assert int(lines[0])==len(lines)-2 and lines[1:3]==['0 0','0 0']
    nodes=[(F(0),0,float('inf'),set()),(F(1),1,1,set())]
    for line in lines[3:]:
        p,h,*edges=map(int,line.split())
        assert h in (0,1) and len(edges)%2==0
        assert all(0<=i<len(nodes) for i in edges[1::2])
        kids=[nodes[i] for i in edges[1::2]]
        c,n,m,axes=zip(*kids)
        used=set.union(*axes)
        if h:
            assert p not in used
            used.add(p)
        nodes.append((sum(c)/(p-h or 1),sum(n),min(m)*(p or 1),used))
    return nodes[-1][:3]


def constructions():
    base={k:read_cost(here/f'k{k:02d}.nrec') for k in [*range(5,40),42,44,45]}
    base[48]=lean_cost()
    for k,parent in [(40,42),(41,42),(43,44),(46,48),(47,48)]:
        c,n,m=base[parent]
        assert k<m
        base[k]=(c+F(1,k),n+1,k)
    return base


def main():
    if not __debug__:
        raise RuntimeError('Use assertions')
    if len(sys.argv) not in (1,3):
        raise SystemExit('verify.py [verify_fixed_cover verify_bi45]')
    results=json.loads((here/'exact.json').read_text())
    if len(sys.argv)==3:
        exe,large=[str(Path(a).resolve()) for a in sys.argv[1:]]
        subprocess.run([exe,'--self-test'],check=True)
    base=constructions()
    for k in range(5,49):
        c,n,m=base[k]
        assert m==k and [str(c),n,int(c*10**10)+1]==results[str(k)]
        if len(sys.argv)==3 and (k<=39 or k in (42,44,45)):
            path=here/f'k{k:02d}.nrec'
            if k==45:
                out=subprocess.check_output([large],input=path.read_bytes()).decode()
            else:
                out=subprocess.check_output([exe,str(path)]).decode()
            assert 'FULL_ON_FINITE_EXITS' in out and 'moduli_distinct=yes' in out
            assert f'minimum={k} ' in out and f'depth_families={n} ' in out
        print(k,n,int(c*10**10)+1,flush=True)
    print('44 cost and minimum checks passed.')
    print('38 .nrec covers verified.' if len(sys.argv)==3 else 'Arithmetic only.')
    print('For the minimum-48 coverage and distinctness proof run verifier/lean48/verify.py separately.')


if __name__=='__main__':
    main()
