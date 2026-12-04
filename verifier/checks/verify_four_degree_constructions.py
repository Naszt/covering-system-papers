"""Check the replacements in the four degree-threshold constructions."""

import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

import verify_f2_degree_eight as binary
import verify_f3_degree_three as ternary
import verify_f45_low_moduli as low


@cache
def terminal(ds, e):
    best = (0,0)
    for order in permutations(range(5)):
        grades = [0]
        for j in order:
            grades = binary.integer_grades(grades,binary.DEG[j],ds[j])
        for small in [(4,)*3+(5,)*6,(5,)*6+(4,)*3]:
            n = len(grades)
            free = small+(6,)*(8+(e>=7))
            for f in range(7,e):
                free += (f,)*binary.prime_count(f)
            for f in free:
                n += n//(2**f-1)
            best = max(best,(n-sum(x<9-e for x in grades),n))
    return best


def count_box(shape, goal):
    return sum(binary.degree(v)==goal for v in binary.expand(shape))


# Three low words, three quadratic digits, eight cubic digits. Pad each word with zeros.
TERNARY_WITNESSES = """
20 00 00 300 00000000
00 200 00 000 00000002
10 10 20 030 00001110
210 10 00 000 00000000
00 21 10 003 11130001
00 10 210 000 00002220
00 10 00 000 00000000
221 10 00 000 00000000
00 220 00 000 00000001
00 10 221 000 00001110
00 00 00 000 00000000
00 00 00 100 00000000
10 10 00 000 00000000
10 00 00 310 00000000
00 10 10 000 11110000
00 10 10 001 11110000
"""


def check_ternary_witnesses(rows,cap):
    moduli = set()
    for line in TERNARY_WITNESSES.strip().splitlines():
        a,b,c,qs,ts = line.split()
        point = [tuple(map(int,w))+(0,)*8 for w in (a,b,c,*qs,*ts)]
        hits = []
        for row in rows:
            modulus = []
            for p,v in sorted(row.items()):
                word,depth = point[p],len(v.word)
                if word[:depth]!=v.word:
                    break
                if v.exit is not None:
                    while depth<cap(p,v.word) and word[depth]==3**ternary.DEG[p]-1:
                        depth += 1
                    if depth==cap(p,v.word) or word[depth]!=v.exit:
                        break
                    depth += 1
                modulus.append((p,depth))
            else:
                hits.append(tuple(modulus))
        assert len(hits)==1 and sum(ternary.DEG[p]*d for p,d in hits[0])==3
        moduli.add(hits[0])
    assert len(moduli)==16


def check_binary():
    data = json.loads(binary.CERTIFICATE.read_text(encoding="utf8"))
    rows, _ = binary.low_stage(data["plane"],data["sextic_target"])
    counts = Counter(low=sum(count_box(binary.low_shape(row),8) for row in rows))
    banks = binary.primary_banks()
    for labels, advances in [(binary.seven.W,1),(binary.seven.R,2),(binary.seven.S,3)]:
        used = set()
        def edge(i,j):
            key = tuple(sorted((i,j%len(labels))))
            assert key[0]!=key[1] and key not in used
            used.add(key)
        for i,label in enumerate(labels):
            e = binary.seven.DEG[label]
            for j in range(1,advances+1):
                edge(i,i+j)
            if e==5 and i<3:
                edge(i,i+3)
            small = [t for t in banks[label] if t.grade+e==8]
            if e==6:
                assert len(small)==3 and len(banks[label])==63
                continue
            # Replace the input containing the largest number of minimum-degree moduli.
            costs = sorted(sum(count_box(s,8-e) for s in t.shapes) for t in small)
            if e==4 or i<3:
                costs.pop()
            counts[label[0]] += sum(costs)
    terminal_edges = set()
    deficits = Counter()
    n7 = 0
    for op, _, words, val in data["actions"]:
        if op=="l":
            counts["l"] += count_box(val,8)
        elif op=="h":
            label, inputs = val
            counts["h"] += sum(count_box(s,8-binary.seven.DEG[label]) for s in inputs)
        else:
            assert op=="p"
            e = 6+val
            usable, raw = terminal(tuple(map(len,words)),e)
            missing = max(0,2**e-1-usable)
            deficits[e,missing] += 1
            assert raw >= 2**e-1
            if missing:
                assert e==7 and missing==2
                for j in (1,2):
                    pair = tuple(sorted((n7,(n7+j)%17)))
                    assert pair not in terminal_edges
                    terminal_edges.add(pair)
            n7 += e==7
    assert deficits=={(6,0):1,(7,0):14,(7,2):3,(8,0):30,(9,0):56}
    print("F2 degree-eight counts",dict(counts),"total",sum(counts.values()))
    assert counts == {"low":35,"W":9,"R":27,"l":24,"h":8}


def check_ternary():
    t = ternary
    native, body = t.pairs_and_triple()
    quadratic = []
    for i,p in enumerate(t.Q):
        old = [row for row in body if p in row]
        helper = t.Q[(i+1)%3]
        for row in old:
            if row[p].exit != 2:
                quadratic.append(row)
        quadratic += [{a:v for a,v in row.items() if a!=p} |
                      {helper:row[p],p:t.Part((),2)} for row in old]
    def cap(p,word):
        return 2 if p>=6 else t.cap(p,word)
    guards = [r if max(r)<6 else {max(r):t.Part((26,26))} for r in t.guards()]
    stages = [native,quadratic,t.cubic_modules(),guards]
    rows = sum(stages,[])
    raw = t.inspect(rows,cutoff=cap)
    assert raw[1] == 3
    # A symbolic row attains its minimum at exactly one tuple of depths.
    minimum_counts = [sum(sum(t.DEG[p]*t.limits(p,v,cap)[0] for p,v in row.items())==3
                          for row in section) for section in stages]
    assert minimum_counts==[10,6,0,0]
    check_ternary_witnesses(rows,cap)
    lcm = t.check_finite_union(rows,cutoff=cap)
    reduced = t.remove_contained(stages,cutoff=cap)
    assert (raw,lcm,reduced)==((17050,3,25),84,([136,1912,12446,29],(3,25),84))
    print("F3 counts",minimum_counts,"raw",raw,"lcm degree",lcm,"reduced",reduced)


def four_bank(pair):
    # An entry is (A type, partial BCD exit word). A type 0 is unrestricted,
    # 1 fixes the first digit 2, and 2+j requires the later first exit to be j.
    w,v = pair
    varying, = [p for p in range(1,4) if w[p]!=v[p]]
    fixed = [p for p in range(1,4) if p!=varying]
    def projection(word,mask):
        return tuple((p,word[p]) for p in fixed+[varying] if mask & (1<<p))
    masks = [0,1<<fixed[0],1<<fixed[1],(1<<fixed[0])+(1<<fixed[1])]
    bank = [[projection(w,m)] for m in masks]
    bank += [[projection(w,masks[i]|1<<varying),projection(v,masks[i+1]|1<<varying)]
             for i in (0,2)]
    rows = [[(a,s) for s in family] for a in (0,1) for family in bank]
    rows += [[(2+j,s) for j in range(3) for s in bank[i+j]] for i in (0,3)]
    # Distinct low modulus regions across and within all fourteen inputs.
    shapes = [(min(a,2),tuple(p for p,_ in s)) for family in rows for a,s in family]
    assert len(rows)==14 and len(shapes)==len(set(shapes))
    return rows


def cubic_partition(q, initial, widths, two_depths=False):
    """Return a feasible number of fresh cubic labels; a signed depth denotes a marked exit."""
    unavailable = q**6
    @cache
    def leaves(ds):
        best = 0
        for order in set(permutations(ds)):
            n = 1
            for d in order:
                n = (abs(d)+1)*n+(n//q if d>0 else 0)
            best = max(best,n)
        for b in sorted(widths):
            best += best//b
        if best>=q**3:
            return 1
        if max(map(abs,ds))>=4:
            return unavailable
        options = []
        for i,d in enumerate(ds):
            def child(value):
                return leaves(tuple(sorted(ds[:i]+(value,)+ds[i+1:])))
            if d>0:
                options.append(q*child(d+1))
            else:
                options.append(child(-d)+child(2 if two_depths else d-1))
        return min(options)
    return leaves(tuple(sorted(initial)))


def check_four():
    low.check(4)
    base,_ = low.build(4)
    words = [w for w in product(range(3),repeat=4) if w[0]==2 and
             not any(all(w[p]==v for p,v in row.items()) for row in base[1:])]
    targets = [tuple(map(int,w)) for w in low.LINES[4]]
    def hit(w,target,digit):
        return all(w[p]==target[p] for p in range(4) if digit & (1<<p))
    survivors = {w:[[d for d in range(16) if not hit(w,t,d)] for t in targets] for w in words}
    def weight(pair):
        return sum(prod(map(len,survivors[w])) for w in pair)
    edges = [edge for edge in combinations(words,2) if sum(a!=b for a,b in zip(*edge))==1]
    # Choose the four fibres with the largest total old mass (lexical tie break).
    pairs = max(((u,v) for u,v in combinations(edges,2) if set(u).isdisjoint(v)),
                key=lambda item: (sum(weight(p) for p in item),item))
    banks = [four_bank(p) for p in pairs]
    total = 0
    left = {}
    cubic_target = (2,2,0,0)
    for w in words:
        # The two auxiliary inputs use helpers (Q1,Q2) and (Q3,Q4), respectively.
        indicators = []
        for g in (0,2):
            group = Counter(tuple(int(hit(w,pair[0],x) or hit(w,pair[1],y)) for pair in pairs)
                            for x,y in product(survivors[w][g],survivors[w][g+1]))
            indicators.append(group)
        remaining = 0
        for j in range(3):
            direct = [sum(any((a<2 or a==2+j) and all(w[p]==d for p,d in s)
                              for a,s in family) for family in bank) for bank in banks]
            for u,cu in indicators[0].items():
                for v,cv in indicators[1].items():
                    remaining += cu*cv*prod(16-direct[i]-u[i]-v[i] for i in range(2))
        if remaining:
            left[w] = remaining
        if w==cubic_target:
            widths = list(map(len,survivors[w]))
            for bank in banks:
                universal = sum(all(any((a<2 or a==2+j) and all(w[p]==d for p,d in s)
                                        for a,s in family) for j in range(3)) for family in bank)
                widths.append(16-universal)
            assert widths==[12,14,15,15,10,7]
            assert cubic_partition(4,(1,-1,-1,-1),widths,two_depths=True)==20
        total += remaining
    assert all(w not in left for pair in pairs for w in pair)
    old_mass = F(1,4)*F(5,16)**3*sum(prod(map(len,survivors[w])) for w in words)/16**4
    assert old_mass==F(18026625,268435456)
    factor = F(1,4)*(1-F(1,4**64))*F(5,16)**3/(3*16**6)
    mass, after = factor*total, factor*(total-left[cubic_target])
    assert (len(left),total,left[cubic_target])==(13,116967613,4617405)
    print("F4 pairs",pairs,"quadratic residual",total,"cubic target",left[cubic_target],
          "quadratic Haar mass",float(mass),"after cubics at most",after,float(after))


def check_five():
    w = (2,1,3,2,1)
    base, modules = low.build(5)
    point = w+(23,)*10
    # Only the three degree-one classes are removed. All first exits here are shallow.
    assert not any(all(point[p]==v for p,v in r.items()) for r in base[3:]+sum(modules,[]))
    other = (2,1,3,2,2)+(23,)*10
    assert not any(all(other[p]==v for p,v in r.items()) for r in base[3:]+sum(modules,[]))
    widths = []
    for i,rows in enumerate(modules,5):
        used = {r[i] for r in rows if all(p==i or p<5 and w[p]==v for p,v in r.items())}
        widths.append(24-len(used))
    assert widths==[18,23,21,22,23,23,16,8,23,20]
    count = cubic_partition(5,(-1,-1,1,-1,-1),widths)
    assert count==30 and count <= (5**3-5)//3
    print("F5 full low fibre",w,"cubic labels",count,"of",40)


def support_gap(q, degrees):
    # Each axis contributes its conditional sum over all positive exponents.
    # For linear axes the pure tail starts with the square.
    @cache
    def evaluate(ds):
        if not ds:
            return F(1)
        others = ds[1:]
        value = evaluate(others)
        for size in range(1,len(ds)):
            for idx in combinations(range(len(others)),size):
                block = (ds[0],)+tuple(others[i] for i in idx)
                weight = prod(F(q,q*(q-1)-1) if d==1 else F(1,q**d-2) for d in block)
                value -= weight*evaluate(tuple(v for i,v in enumerate(others) if i not in idx))
        return value
    for size in range(len(degrees)+1):
        assert all(evaluate(ds)>0 for ds in set(combinations(degrees,size)))
    v = prod(1-(F(1,q*(q-1)) if d==1 else F(1,q**d-1)) for d in degrees)
    return v*evaluate(degrees)


if __name__ == "__main__":
    check_binary()
    check_ternary()
    check_four()
    check_five()
    for q, high in [(4,(3,)),(5,(2,2,2)),(5,(2,2,3,3)),(5,(2,2,2,4))]:
        print("Haar gap",q,high,support_gap(q,(1,)*q+high))
