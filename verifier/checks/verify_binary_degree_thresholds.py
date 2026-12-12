"""Check the displayed degree-four/five grids and the full-power upper bounds."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def cell(index, depth):
    return index >> (4 - min(depth, 4))


def matrices():
    rows = [
        ['—', '—', '1/2', '1/2', '1/3'],
        ['—', '1/1', '3/3', '2/6', '2/7'],
        ['3/1', '1/2', '1/2', '3/3', '3/2'],
        ['5/1', '2/3', '3/1', '5/3', '5/2'],
        ['4/1', '3/3', '4/1', '2/3', '2/2'],
    ]
    assert len(rows) == 5 and all(len(row) == 5 for row in rows)
    hits = [0] * 256
    for x,y in product(range(16), repeat=2):
        count = int(x < 2) + int(y < 2)
        for a,row in enumerate(rows,1):
            for b,entry in enumerate(row,1):
                if entry.strip() != "—":
                    assert a+b >= 4
                    count += (cell(x,a),cell(y,b)) == tuple(map(int,entry.strip().split("/")))
        assert (count == 0) == ((x >= 8 and y >= 8) or (x in (2,3) and y in (6,7)))
        assert (count == 2) == (x<2 and y<2) and count <= 2
        hits[16*x+y] = count
    assert hits.count(0) == 68

    planes = [
        [
            '-   -   -   -   -   0/1',
            '-   -   -   -   1/0 1/4',
            '-   -   -   3/1 2/5 3/5',
            '-   -   2/0 5/1 4/2 0/0',
            '-   3/1 6/0 0/1 8/3 9/3',
            '2/0 0/1 1/2 3/1 3/0 7/3',
        ],
        [
            '-     -     -     0/2/0 0/6/1  0/7/0',
            '-     -     0/1/2 1/3/2 1/7/1  1/6/0',
            '-     1/1/2 0/1/1 1/2/1 0/6/0  1/7/1',
            '3/0/0 2/1/1 3/2/1 3/6/1 3/15/1 2/6/0',
            '1/0/1 5/1/0 7/0/1 1/1/0 7/0/2  7/14/1',
            '1/0/2 4/1/0 1/3/0 -     7/2/2  6/14/1',
        ],
    ]
    assert len(planes) == 2
    covered = set()
    for z,plane in enumerate(planes):
        assert len(plane) == 6
        for a,row in enumerate(plane):
            assert len(row.split()) == 6
            for b,entry in enumerate(row.split()):
                if entry == "-":
                    continue
                pos = tuple(map(int,entry.split("/")))
                assert len(pos) == 2+z and a+b+2*z >= 5
                for x,y in product(range(16), repeat=2):
                    if (cell(x,a),cell(y,b)) == pos[:2]:
                        for k in ([pos[2]] if z else range(3)):
                            covered.add((x,y,k))
    assert covered == {(x,y,k) for x,y,k in product(range(16),range(16),range(3))
                       if min(x,y)<8}
    print("Grid holes: 68/256 at degree four; 64/256 in every degree-five slice")


def gap(degrees, threshold):
    axes = range(len(degrees))
    capacity = {s: prod(F(1, 2**degrees[i]-1) for i in s)
                for k in range(1,len(degrees)+1) for s in combinations(axes,k)}
    for e in product(range(threshold), repeat=len(degrees)):
        d = sum(a*b for a,b in zip(degrees,e))
        if 0 < d < threshold:
            capacity[tuple(i for i in axes if e[i])] -= F(1, 2**d)
    avoided = [1-capacity[i,] for i in axes]
    conditional = sum(c/prod(avoided[i] for i in s)
                      for s,c in capacity.items() if len(s)>1)
    assert conditional < 1
    return prod(avoided) * (1-conditional)


if __name__ == "__main__":
    matrices()
    for degrees,k,expected in [((1,1),4,F(17,64)), ((1,1,2),5,F(127,12288)),
                               ((1,1,2,3),6,F(1215,917504))]:
        result = gap(degrees,k)
        assert result == expected
        print(degrees,k,result)
