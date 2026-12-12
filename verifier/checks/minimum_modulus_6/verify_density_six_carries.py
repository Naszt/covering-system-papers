"""Check the three carry tables without using an optimizer."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from verify_density_six_second_level import price, CORE, PRIMES
from verify_density_six_mixed import builder, EXTRA

P = (3, 5, 7, 11, 13)
# Five state digits, zero-based index of the merging axis, number of groups.
TABLES = {
    16: """
0000141 0001031 0001131 0010021 0010121 0011021 0011121 0100012
0100141 0101011 0101111 0110021 0110121 0111021 0111121 0200012
0200112 0201031 0201131 0210021 0210121 0211021 0211121 1000005
1000104 1001031 1001131 1010021 1010121 1011021 1011121 1100011
1100103 1101011 1101111 1110002 1110102 1111002 1111102 1200001
1200011 1200111 1201003 1201103 1210002 1210102 1211002 1211102
""",
    19: """
0000141 0001031 0001131 0010022 0010121 0011031 0011121 0100012
0100112 0101012 0101112 0110021 0110121 0111021 0111121 1000004
1000141 1001031 1001131 1010003 1010121 1011002 1011121 1100001
1100011 1100101 1100111 1101001 1101011 1101101 1101111 1110021
1110121 1111021 1111121 2000003 2000103 2001003 2001102 2010003
2010102 2011021 2011102 2100002 2100102 2101002 2101102 2110002
2110102 2111002 2111102
""",
    22: """
0000141 0001031 0001131 0010022 0010122 0011031 0011131 0100013
0100141 0101031 0101141 0110011 0110021 0110111 0110121 0111011
0111021 0111111 0111121 0200013 0200141 0201031 0201112 0210012
0210112 0211012 0211112 1000004 1000141 1001001 1001031 1001141
1010001 1010021 1010101 1010121 1011021 1011121 1100002 1100102
1101011 1101101 1101111 1110002 1110102 1111002 1111102 1200002
1200103 1201002 1201112 1210002 1210102 1211002 1211102 2000003
2000103 2001004 2001104 2010003 2010103 2011021 2011121 2100002
2100102 2101011 2101111 2110002 2110102 2111002 2111102 2200002
2200103 2201002 2201103 2210002 2210102 2211002 2211102
""",
}
START = F(
    313433106840896305164794915296584919576787968046255005991170680428436693308598868807,
    304018163812690876231933682728364974118609823917742409649871509231200496517120000000)


def table(k):
    expand = {16: (5,), 19: (3,), 22: (3, 5)}[k]
    widths = [(1, p, p-1) if p in expand else (1, p-1) for p in P]
    states = list(product(*(range(len(w)) for w in widths)))
    incoming, outgoing = Counter(), Counter()
    zero = (0,)*5
    outgoing[zero] = k
    for word in TABLES[k].split():
        *v, i, n = map(int, word)
        s = tuple(v)
        assert s in states and v[i] > 0 and n > 0
        outgoing[s] += n*widths[i][v[i]]
        v[i] -= 1
        incoming[tuple(v)] += n
    mass = defaultdict(F)
    count = 0
    for s in states:
        free = [p for p, j in zip(P, s)
                if j == 0 and p != 13 and (p != 3 or k != 16)]
        prices = sorted(b*prod(y) for b in (1, 1, 2, 4)
                        for y in product(*[(1, p) for p in free]))
        r = outgoing[s]-incoming[s]
        assert 0 <= r <= len(prices)
        used = prices[:r]
        assert not used or max(used) <= 7  # hence every input contains 11
        den = prod(prod(w[:j+1]) for j, w in zip(s, widths))
        for c in used:
            mass[c] += F(1, den)
        count += r
        if k == 16 and s == zero:
            assert used.count(7) <= 1
        if k == 16 and s == (1, 0, 0, 0, 0):
            assert 7 in used
        if k == 22 and s == zero:
            assert used.count(7) == 2
    assert sum(mass.values()) == k
    result = sum(c*v for c, v in mass.items())
    print(k, result, count, dict(mass), flush=True)
    return result


def lower():
    c = F(1001, 192)
    caps = {1: c, 2: c/2, 4: c/2, 5: 4*c/5}

    def bound(n, t):
        return n*t-sum((t-i)*a for i, a in caps.items() if i < t)

    assert bound(16, 7) == F(24731, 480)
    caps[3] = 2*c/3
    caps[6] = c/3-1
    assert min(6+bound(18, 5), bound(19, 7)) == F(16637, 288)


def main():
    lower()
    k, h, j = map(table, (16, 19, 22))
    assert (k, h, j) == (F(24731,480), F(16637,288), F(70103,900))
    saving = (F(8371,160)-k)*(F(1,16*17)+(F(1,16)+F(17,16*18))/19)/1540
    print("K", float(saving), flush=True)
    d = {2: 2, 3: 1, 5: 1, 7: 1, 11: 1}
    old = builder(d)
    aux = (13,)+EXTRA[3:]
    assert aux[1] == 41
    tail = old(23, aux, {})[0]
    # 19 direct inputs, evaluated independently as a 20-way formal arrow.
    direct = old(20, aux, {})[0]*19
    assert direct == F(84193,1440)
    saving += (direct-h+tail-j/22)/(4620*23)
    print("with 23", tail, direct, float(saving), float(START-saving), flush=True)
    large = tuple(p for p in PRIMES if p > 43)
    for q, a in [(43, (13,41)), (41, (13,))]:
        v = price(d | {23: 1}, CORE+(23,), q, a+large)
        assert v < 7
        print(q, v, float(v), flush=True)
        saving += (7-v)/(4620*23**2)
    total = START-saving
    print("saving", float(saving), "total", total, float(total))
    assert total < F(1030955659,10**9)
    return START,total


if __name__ == "__main__":
    start_cost, end_cost = main()
