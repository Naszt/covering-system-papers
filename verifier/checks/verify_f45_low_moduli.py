"""Exit tables with one linear modulus over F4 and three over F5."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


CORE = {
    4: "02.. 1.0. .11. 121. 0..2 .0.0 00.1 ..21 1.22 .120 1220",
    5: ("11... 0.0.. .22.. 012.. 2..3. .2.2. 12.3. ..10. 0.13. .211. 2120. "
        "2...3 .0..2 10..3 ..1.0 2.0.0 .02.0 100.0 ...11 2..12 .0.21 10.31 "
        "..001 0.213 .0201 00231"),
}
LINES = {
    4: ("0100", "0101", "1011", "1012"),
    5: ("21210 21220", "00113 00123", "21002 22002", "01112 01113",
        "12010 12012 12013", "00203 00223 00233", "21022 21122 21222",
        "21021 21121 21221", "12000 12001 12002 12003", "01120 01121 01122 01123"),
}


def project(word, mask):
    return {p: int(c) for p, c in enumerate(word) if mask & (1 << p)}


def line_inputs(points, helpers):
    """Return 24 input families. A family may contain a secondary quadratic."""
    varying, = [p for p, col in enumerate(zip(*points)) if len(set(col)) > 1]
    common = [m for m in range(32) if not m & (1 << varying)]
    separate = iter(m | (1 << varying) for m in common)
    inputs = [[project(points[0], m)] for m in common]
    for g in range(8):
        family = []
        direct = points
        if g < len(helpers):
            for i, rows in enumerate(line_inputs(points[:2], ())):
                family.extend(r | {helpers[g]: i} for r in rows)
            direct = points[2:]
        family.extend(project(w, next(separate)) for w in direct)
        inputs.append(family)
    assert next(separate, None) is None and len(inputs) == 24
    return inputs


def build(q):
    k = 1 if q == 4 else 3
    base = [{p: q-2} for p in range(k)]
    base += [{p: int(c) for p, c in enumerate(w) if c != "."} for w in CORE[q].split()]
    modules = []
    for j, line in enumerate(LINES[q]):
        points = line.split()
        if q == 4:
            inputs = [[project(points[0], mask)] for mask in range(16)]
        else:
            h = 4*(len(points)-2)
            assert h <= j
            inputs = line_inputs(points, tuple(range(q, q+h)))
        modules.append([row | {q+j: a} for a, family in enumerate(inputs) for row in family])
    return base, modules


def check(q):
    base, modules = build(q)
    rows = base + [row for module in modules for row in module]
    supports = [tuple(sorted(row)) for row in rows]
    assert len(set(supports)) == len(rows)
    def width(p):
        if p < q:
            return q-1
        return q*q if q == 4 else q*q-1
    assert all(0 <= v < width(p) for row in rows for p, v in row.items())
    holes = []
    for low in product(range(q-1), repeat=q):
        def active(row):
            return all(p >= q or low[p] == v for p,v in row.items())
        if any(active(row) for row in base):
            continue
        holes.append(low)
        for j, module in enumerate(modules):
            digits = set()
            indirect = defaultdict(set)
            for row in module:
                if not active(row):
                    continue
                d = row[q+j]
                extras = [p for p in row if q <= p < q+j]
                if extras:
                    p, = extras
                    indirect[d, p].add(row[p])
                else:
                    digits.add(d)
            digits.update(d for (d,p), labels in indirect.items() if len(labels) == q*q-1)
            if len(digits) == width(q+j):
                break
        else:
            raise AssertionError(("uncovered exit vector", low))

    k = 1 if q == 4 else 3
    assert all((p,) not in supports for p in range(k,q))
    if q == 4:
        # Quadratic digits are fixed at depth one. A fresh quadratic tags the A tail.
        caps = [16,2,2,2] + [1]*4
        guard_count = 3+16
    else:
        caps = [125]*3 + [2,2] + [26]*10
        guard_count = 2 + 3*125 + 10*25
        # Both directions may use a vacant edge: only the guarded axis is deep.
        partner = (1,0,3,2,5,4,7,6,9,8)
        for i,j in enumerate(partner):
            edge = {q+i, q+j}
            assert all(not edge.issubset(s) for s in supports)
    count = sum(prod(caps[p] for p in s) for s in supports) + guard_count
    assert count == (2307 if q == 4 else 394148086534)
    linear = sum(len(s) == 1 and s[0] < q for s in supports)
    assert (len(holes), linear) == ((4, 1) if q == 4 else (26, 3))
    if q == 4:
        words = ((2,)+z for z in product(range(3),repeat=3))
        missed = [w for w in words if not any(all(w[p] == v for p,v in row.items())
                                               for row in base[1:])]
        mass = F(1,4)*F(5,16)**3*sum(
            prod(1-F(2**sum(a == int(b) for a,b in zip(w,target)),16) for target in LINES[4])
            for w in missed)
        assert len(missed) == 17 and mass == F(18026625,268435456)
    print(f"q={q}: {len(holes)} holes closed, {len(rows)} supports, "
          f"{linear} degree-one moduli, {count} finite classes")


if __name__ == "__main__":
    for field_size in (4, 5):
        check(field_size)
