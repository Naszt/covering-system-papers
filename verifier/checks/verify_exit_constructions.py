"""Recheck the small exit tables and their finite completions using only Python."""
from argparse import ArgumentParser
import json
from itertools import combinations, product
from math import prod
from pathlib import Path


TABLES = Path(__file__).resolve().parents[1] / "examples/exit-tables.json"


def matches(row, point):
    return all(c == "." or int(c) == v for c, v in zip(row, point, strict=True))


def support(row):
    return tuple(i for i, c in enumerate(row) if c != ".")


def check_table(rows, sizes):
    supports = {support(row) for row in rows}
    assert len(supports) == len(rows) and () not in supports
    for pt in product(*(range(b) for b in sizes)):
        assert any(matches(row, pt) for row in rows), pt
    return supports


def close_spare_supports(q, rows, assignments):
    r = q-1
    supports = check_table(rows, [r]*q)
    assert all(tuple(i for i in range(q) if i == j) in supports
               and "."*j + "0" + "."*(q-1-j) in rows for j in range(q))
    depth = max(r**(len(s)-1) for s, _ in assignments)
    repairs = {}
    tail_limit = {}
    for axes, directions in assignments:
        assert axes not in supports
        all_r = {j: (r,) for j in axes}
        def add(words):
            key = tuple(len(words.get(j, ())) for j in range(q))
            assert key not in repairs
            repairs[key] = words
        add(all_r)
        for j in directions:
            others = [i for i in axes if i != j]
            vectors = [v for v in product(range(1, q), repeat=len(others))
                       if v != (r,)*len(others)]
            vectors.sort(key=lambda v: (-v.count(r), v))
            tail_limit[j] = (others, dict(zip(vectors, range(2,len(vectors)+2))))
            for exponent, digits in enumerate(vectors, 2):
                add({j: (r,)*exponent} | {i: (v,) for i, v in zip(others, digits)})
    # One tail is fixed throughout depth N. Other coordinates are arbitrary
    # after their first digit, so require a repair using only their first digit.
    for j in range(q):
        for pt in product(range(1, q), repeat=q):
            if pt[j] == r:
                assert any(all(word == ((r,)*len(word) if i == j else (pt[i],))
                               for i, word in patch.items()) for patch in repairs.values())
    unpruned = sum(depth**len(support(w)) for w in rows) + len(repairs)
    row_axes = [support(w) for w in rows]
    matching = {x: [j for j,w in enumerate(rows) if matches(w,x)]
                for x in product(range(r), repeat=q)}
    kept = [set() for w in rows]
    for j,w in enumerate(rows):
        if len(row_axes[j]) == 1 and "0" in w:
            kept[j].add((1,))

    # An initial digit h<r forces an immediate exit. For h=r, a repair
    # bounds the depth of the eventual exit in every still uncovered box.
    for head in product(range(1,q), repeat=q):
        if any(all(head[i] == r for i in axes) for axes,_ in assignments):
            continue
        labels = [(h,) if h != r else range(r) for h in head]
        ranges = []
        for j,h in enumerate(head):
            if h != r:
                ranges.append((1,))
            else:
                others, depths = tail_limit[j]
                ranges.append(range(2, depths[tuple(head[i] for i in others)]+1))
        winners = set()
        for labels_here in product(*labels):
            row = min(matching[labels_here],
                      key=lambda j: prod(len(ranges[i]) for i in row_axes[j]))
            winners.add(row)
        for row in winners:
            kept[row].update(product(*(ranges[i] for i in row_axes[row])))
        # Check coverage from the actual retained sets on the largest possible
        # exponent tuple; lowering an exponent above two preserves membership.
        for x in product(*labels):
            assert any(tuple(max(ranges[i]) for i in row_axes[j]) in kept[j]
                       for j in matching[x])
    for family in kept:
        for exponents in family:
            for i,d in enumerate(exponents):
                if d > 2:
                    assert exponents[:i] + (d-1,) + exponents[i+1:] in family
    return unpruned, sum(map(len,kept)) + len(repairs)


def small_fields():
    tables = json.loads(TABLES.read_text(encoding="utf8"))["small_fields"]
    check_table(["0.", ".0", "11"], (2, 2))
    # Prefixes run from the root down. Empty words are unrestricted.
    exits = (("0", "20"), ("1", "21"))
    three_rows = [(w,"","") for w in exits[0]] + [("",w,"") for w in exits[0]]
    three_rows.extend((a,b,"") for a,b in product(exits[1], repeat=2)
                      if len(a)+len(b) <= 3)
    three_rows.extend([("","","0"), ("2","","1"), ("22","","2"),
                       ("","22","1"), ("","2","2")])
    three = len(three_rows)
    assert len({tuple(map(len, row)) for row in three_rows}) == three
    words = ["".join(w) for w in product("012", repeat=2)]
    for pt in product(words, words, "012"):
        assert any(all(x.startswith(w) for x,w in zip(pt,row)) for row in three_rows)
    four = close_spare_supports(4, tables["finite-q4"],
                                [((0, 1), (0, 1)), ((2, 3), (2, 3))])
    old = tables["q=5"]
    initial = [row for row in old if row[-1] == "."]
    holes = [pt for pt in product(range(4), repeat=4)
             if not any(matches(row[:4], pt) for row in initial)]
    assert [sum(pt[-1] == d for pt in holes) for d in range(4)] == [0,9,11,2]
    five_rows = initial + tables["finite-q5-last"]
    five = close_spare_supports(5, five_rows, [((0, 1, 4), (0, 1, 4)),
                                               ((2, 3, 4), (2, 3))])
    assert (three, four, five) == (12, (112,73), (1411741,17194))
    print("F3, F4, F5 finite classes:", three, four[1], five[1])


def eisenstein():
    rows = "0... .0.. 11.. ..0. 1.1. .22. 123. ...0 1..1 .2.2 12.3 ..44 1.54 .245 1255".split()
    check_table(rows, (2, 3, 6, 6))
    old = set()
    for j in range(1,13):
        bounds = (j, 13-j, 13-j, j)
        for row in rows:
            axes = [range(1,d+1) if c != "." else (0,) for c,d in zip(row,bounds)]
            old.update(product(*axes))
    count = len(old) + 1 + 4*12
    assert count == 7379
    print("Eisenstein exit atoms, finite classes:", 2*3*6*6, count)


def eisenstein_self_finish():
    # Branch labels are the first nonrecursive digits. Only the ternary
    # coordinate distinguishes the first digit from the branch of its suffix.
    ternary = ((0, 0), (1, 0), (1, 1), (2, 0), (2, 1))
    for (first, following), four, seven, star in product(
        ternary, range(3), range(6), range(6)
    ):
        branch = following if first == 2 else first
        first_line = branch == 0 or four == 0 or (four == 1 and branch == 1)
        second_line = (
            seven == 0
            or (seven == 1 and first == 1)
            or (seven == 2 and four == 2)
            or (seven == 3 and four == 2 and first == 1)
            or (seven == 4 and first == 1 and (following == 0 or four == 2))
        )
        third_line = (
            star == 0
            or (star == 1 and first == 2)
            or (star == 2 and first == 2 and following == 1)
            or (star == 3 and four == 2)
            or (star == 4 and first == 2 and four == 2)
            or (star == 5 and first == 2 and following == 1 and four == 2)
        )
        fourth_line = seven == 5 and (
            star == 1 or (star == 2 and first == 1)
            or (star == 4 and four == 2)
            or (star == 5 and first == 1 and four == 2)
        )
        assert first_line or second_line or third_line or fourth_line

    # Closed intervals of exponents for each summand. Infinity denotes an
    # arrow of unbounded depth. Each vector within a summand has one class.
    zero, one = (0, 0), (1, 1)
    positive, at_least_two = (1, float("inf")), (2, float("inf"))
    boxes = [
        (positive, zero, zero, zero),
        (zero, positive, zero, zero),
        (positive, positive, zero, zero),
    ]
    ternary_quaternary = list(product((zero, one, at_least_two), (zero, positive)))
    for a, b in ternary_quaternary:
        boxes.extend(((a, b, positive, zero), (a, b, zero, positive)))
    for a, b in product((zero, one), (zero, positive)):
        boxes.append((a, b, positive, positive))
    assert len(boxes) == 19
    for left, right in combinations(boxes, 2):
        assert any(
            l_max < r_min or r_max < l_min
            for (l_min, l_max), (r_min, r_max) in zip(left, right, strict=True)
        )
    unused = (2, 0, 1, 1)
    assert not any(
        all(lower <= e <= upper for e, (lower, upper) in zip(unused, box, strict=True))
        for box in boxes
    )
    print("Eisenstein self-finish: 540 branch combinations, disjoint moduli, unused exponent vector (2, 0, 1, 1)")

def gaussian():
    # Binary states 0, 10, 11. A tuple (j,k) gives exits on the two five-axes.
    for binary, j, k in product(("0","10","11"), range(4), range(4)):
        bare = binary == "11"
        star = j == 0 or (j == 1 and binary != "0") or (j >= 2 and binary == "10")
        outer = k == 0 or (k in (1,2) and binary == "0") or (
            k == 3 and (j == 1 or (j in (2,3) and binary == "0")))
        assert bare or star or outer
    # All retained exponent vectors, including the absolute depth of each binary arrow.
    used = set()
    def add(a,b,c,d=0):
        t = (a,b,c,d)
        assert t not in used
        used.add(t)
    for a in range(3,25):
        add(a,0,0)
    for b in range(1,9):
        for a in range(18-b):
            add(a,b,0)
    for c in range(1,9):
        for a in range(10-c):
            add(a,0,c)
        for b in range(1,10-c):
            for a in range(10-c):
                add(a,b,c)
    # Independently union the allowed old exponents over actual U-digits.
    active = set()
    for j in range(1,9):
        active.update((a,0,0,0) for a in range(3,17+j))
        active.update((a,b,0,0) for b in range(1,j+1) for a in range(18-j))
        active.update((a,b,c,0) for c in range(1,10-j)
                      for b in range(j+1) for a in range(j+1))
    assert active == used
    add(0,0,0,1)
    for i, last in enumerate((24,8,8)):
        for a in range(1,last+1):
            add(*[a if j == i else 0 for j in range(3)],1)
    assert min(prod(n**e for n,e in zip((2,5,5,9),v)) for v in used) == 5
    assert len(used) == 455
    print("Gaussian exit atoms, finite classes:", 3*4*4, len(used))


def shifted_fibre():
    cells = json.loads(TABLES.read_text(encoding="utf8"))["shifted"]
    rows = ["".join(cells[i:i+4]).replace("*",".") for i in range(0,len(cells),4)]
    assert len({support(row) for row in rows}) == len(rows) == 15
    holes = [p for p in product(range(2),range(4),range(5),range(5))
             if not any(matches(row,p) for row in rows)]
    assert holes == [(1,3,3,4)]
    for s,t,expected in [(20,20,0),(20,21,4),(19,22,2),(20,24,16)]:
        grid = set(product(range(s),range(t)))
        rest = sorted((a,b) for a,b in grid if a >= 16 and b >= 16)
        uncovered = set(rest) - set(rest[:16])
        assert len(uncovered) == expected
        print("Squarefree side", s, t, "uncovered:", len(uncovered))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--cyclotomic", action="store_true",
                        help="replay the cyclotomic constructions without draft files")
    options = parser.parse_args()
    if not options.cyclotomic:
        small_fields()
    eisenstein_self_finish()
    eisenstein()
    gaussian()
    if not options.cyclotomic:
        shifted_fibre()
