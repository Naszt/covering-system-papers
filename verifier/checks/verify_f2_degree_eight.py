"""Replay a prefix construction over F_2[x] and verify the degree-eight threshold."""

import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path

import verify_f2_degree_seven as seven

CERTIFICATE = Path(__file__).resolve().parents[1] / "examples" / "f2_degree_eight.json"

AX = ("X", "Y", "Z", "U", "V")
DEG = (1, 1, 2, 3, 3)
CAP = 15  # All literal exponents and ray starts are at most this large.


def degree(depths):
    return sum(abs(k)*e for k, e in zip(depths, DEG))


def low_stage(plane, sextic_target):
    rows, targets = [], []
    partition = []
    for u, v, p in [("00","0","Z"), ("00","1","U"), ("01","0","V")]:
        target = seven.xy(seven.fixed(u), seven.fixed(v))
        partition.append(target)
        if p == "Z":
            family = seven.b1(u, v)
            seven.check_cover(target, [family])
        else:
            good = seven.b8(u, v)
            bank = good + [[seven.xy(seven.fixed(u[:1]))]]
            seven.check_cover(target, bank)
            family = seven.two_levels(p, good, bank)
        rows.extend(family)
        for row in family:
            assert seven.min_degree(row) >= 7
            if seven.min_degree(row) == 7:
                cell = dict(target)
                for axis, part in row.items():
                    w = part.word if part.exit is None else part.word+(part.exit,)
                    old = cell.get(axis, seven.ROOT).word
                    assert w[:len(old)] == old or old[:len(w)] == w
                    cell[axis] = seven.Axis(max(w, old, key=len))
                targets.append(cell)
    assert len(targets) == 24
    partition.extend(seven.xy(seven.fixed(x),seven.fixed(y))
                     for x,y in (("10","10"),("10","11"),("11","00"),("11","11")))
    for x,y in (("01","1"),("10","0")):
        partition.extend(seven.xy(seven.fixed(x),seven.fixed(y)) | {"Z":seven.arrow("",i)}
                         for i in range(3))
    for y in ("01","10"):
        partition.extend(seven.xy(seven.fixed("11"),seven.fixed(y)) | {"Z":seven.fixed(str(i))}
                         for i in range(4))
    seven.check_cover({}, [partition])
    # This independently checks the actual plane, including both binary tail families.
    # Each ray is ultimately closed by the common finite completion.
    boxes=[]
    for a,x,b,y in plane:
        def coordinate(k, word):
            assert all(c in "01" for c in word)
            assert k == (len(word) if k>=0 else -len(word)-1) and len(word)<=8
            return seven.fixed(word) if k>=0 else seven.arrow(word)
        row=seven.xy(coordinate(a,x),coordinate(b,y))
        assert seven.min_degree(row)>=8
        rows.append(row)
        boxes.append((x,y))
    assert tuple(sextic_target) == ("111","1101")
    boxes.append(tuple(sextic_target))
    for x,y in product(range(64),repeat=2):
        assert any(("11"+format(x,"06b")).startswith(w) and
                   ("11"+format(y,"06b")).startswith(v) for w,v in boxes)
    targets.append(seven.xy(*map(seven.fixed,sextic_target)))
    return rows, targets


@dataclass
class Family:
    grade: int
    # Low-axis modulus regions on leaves which contain no auxiliary factor of degree >=4.
    shapes: tuple


def grow(bank, e, depth, column=None):
    """A node has ancestors and a grouped arrow; depth -1 is a single root exit."""
    width = 2**e-1
    output = []
    def attach(term, power, weight):
        if column is None:
            shapes = term.shapes if power == 0 else ()
        else:
            shapes = tuple(s[:column]+(power,)+s[column+1:] for s in term.shapes)
        return Family(term.grade+weight, shapes)
    for j in range(max(0,depth)+1):
        output.extend(attach(t,j,j*e) for t in bank)
    if depth == -1:
        output.extend(attach(t,-1,e) for t in bank)
    else:
        for i in range(0,len(bank)-width+1,width):
            children = [attach(t,-depth-1,(depth+1)*e) for t in bank[i:i+width]]
            output.append(Family(min(t.grade for t in children),
                                 tuple(s for t in children for s in t.shapes)))
    return sorted(output, key=lambda t:-t.grade)


def primary_banks():
    def initial(depths):
        bank = [Family(0, ((0,)*5,))]
        for j, d in enumerate(depths):
            bank = grow(bank, DEG[j], d, j)
        return bank
    w = initial((2,2,0,0,0))
    assert w[14].grade >= 4
    banks = {p:w[:15] for p in seven.W}
    r = initial((2,1,-1,0,0))
    for _ in seven.W:
        r = grow(r,4,0)
    good = [t for t in r if t.grade >= 3]
    assert len(r) >= 31 and len(good) >= 29
    # For R_i use the next two R labels cyclically. Their 31 inputs
    # are from r and contain no R. No unordered pair is used in reverse.
    pairs = {frozenset((i,(i+j)%6)) for i in range(6) for j in (1,2)}
    assert len(pairs) == 12
    banks.update({p:good[:29]+[Family(5,()),Family(5,())] for p in seven.R})
    s = initial((2,2,1))
    for e, col in [(5,None)]*5+[(3,3)]+[(4,None)]*3+[(3,4),(5,None)]:
        s = grow(s,e,0,col)
    assert s[62].grade >= 2
    banks.update({p:s[:63] for p in seven.S})
    return banks


def integer_grades(bank, e, d):
    width = 2**e-1
    direct = [v+j*e for v in bank for j in range(d+1)]
    grouped = [v+(d+1)*e for v in bank[width-1::width]]
    return sorted(direct+grouped, reverse=True)


@lru_cache(None)
def terminal_count(ds, terminal_degree):
    best = 0
    orders = [range(5), sorted(range(5),key=lambda j:(ds[j]==0,DEG[j],j)),
              (1,0,2,4,3)]
    for order in orders:
        low = [0]
        for j in order:
            low = integer_grades(low, DEG[j], ds[j])
        for tail in [(4,)*3+(5,)*6+(6,)*8,(5,)*6+(4,)*3+(6,)*8]:
            n = len(low)
            for e in tail:
                n += n//(2**e-1)
            if terminal_degree >= 7:
                n += n//63  # Include the ninth sextic after the original eight.
            for e in range(7,terminal_degree):
                for _ in range(prime_count(e)):
                    n += n//(2**e-1)
            # Every group appended after the five low axes has grade at least 4.
            best = max(best,n-sum(v<8-terminal_degree for v in low))
    return best


@lru_cache(None)
def prime_count(d):
    return (2**d-sum(k*prime_count(k) for k in range(1,d) if d%k==0))//d


def low_shape(row):
    return tuple(len(a.word) if a.exit is None else -len(a.word)-1
                 for a in (row.get(p,seven.ROOT) for p in AX))


def expand(shape):
    assert all(abs(x) <= CAP for x in shape)
    return product(*[(x,) if x>=0 else range(-x,CAP+1) for x in shape])


def inside(point, shape):
    return all((v==s if s>=0 else v>=-s) for v,s in zip(point,shape))


def subcell(cell, parent):
    return all(w[:len(v)] == v for w,v in zip(cell,parent))


def overlap(a,b):
    return all(w[:len(v)]==v or v[:len(w)]==w for w,v in zip(a,b))


def weight(cell):
    return Fraction(1, 2**degree(tuple(map(len,cell))))


def slot(ds,s):
    assert len(s)==5
    assert all(0<=v<=d or (j<2 and v==-d-1) for j,(d,v) in enumerate(zip(ds,s)))
    return tuple(expand(s))


def verify():
    data=json.loads(CERTIFICATE.read_text(encoding="utf8"))
    actions = data["actions"]
    old, targets = low_stage(data["plane"],data["sextic_target"])
    roots = [tuple(t.get(p,seven.ROOT).word for p in AX) for t in targets]
    used=set()
    for row in old:
        keys={key for key in expand(low_shape(row)) if degree(key)>=8}
        assert used.isdisjoint(keys)
        used.update(keys)
    banks=primary_banks()
    occupied=defaultdict(set)
    groups=defaultdict(list)
    terminals=Counter()
    for op,i,words,value in actions:
        cell=tuple(map(tuple,words))
        assert len(cell)==5 and all(0<=j<2**e for e,w in zip(DEG,cell) for j in w)
        assert 0<=i<len(roots) and subcell(cell,roots[i])
        ds=tuple(map(len,cell))
        if op=="l":
            shape=tuple(value)
            keys=slot(ds,shape)
            assert degree(shape)>=8 and used.isdisjoint(keys)
            used.update(keys)
        elif op=="h":
            p,shapes=value
            assert p in banks and len(shapes)==2**seven.DEG[p]-1
            for s in shapes:
                assert degree(s)+seven.DEG[p]>=8
                keys=slot(ds,s)
                assert occupied[p].isdisjoint(keys)
                assert all(not inside(v,shape) for v in keys for t in banks[p] for shape in t.shapes)
                occupied[p].update(keys)
        elif op=="p":
            e=6+value
            assert 6<=e<=9
            assert terminal_count(ds,e)>=2**e-1
            terminals[e]+=1
        else:
            raise ValueError(op)
        groups[i].append(cell)
    assert set(groups)==set(range(len(roots)))
    for i,cells in groups.items():
        assert sum(map(weight,cells))==weight(roots[i])
        assert all(not overlap(a,b) for k,a in enumerate(cells) for b in cells[:k])
    assert all(n<=prime_count(e)-(8 if e==6 else 0) for e,n in terminals.items())
    assert any(a==8 and b==0 for a,_,b,_ in data["plane"])
    assert Counter(row[0] for row in actions)=={"l":154,"h":2,"p":104}
    assert terminals=={6:1,7:17,8:30,9:56}
    print("binary rectangles",len(data["plane"]),"target grid",64**2)
    print("target cells",len(roots),"patched",len(groups),"remaining",0)
    print("actions",len(actions),"terminal labels by degree",dict(sorted(terminals.items())))


if __name__=="__main__":
    verify()
