"""Mixed basic axes and auxiliary primes in the 11-adic head for sigma(6).

The verifier retains a synthesis tree (counts, group sizes, depth bands).
Replaying it certifies the cost and the number of parameter leaves, keeping
every large-prime support that can collide with an older row.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

CORE = (2, 3, 5, 7, 11)
EXTRA = (29, 31, 37, 41, 43, 47, 53, 59, 61, 67)
PRIORITY = (19, 17, 23, 13)
LIMIT = 66
SCALE = prod(p - 1 for p in CORE + PRIORITY + EXTRA)
INF = float("inf")
PLANS = {
    19: {31: (47, 43, 41, 37), 29: (43, 41, 37), 23: (41, 37)},
    17: {29: (43, 41, 37, 31), 23: (41, 37, 31)},
    23: {37: (59, 53, 47, 43, 41), 31: (53, 47, 43, 41), 29: (47, 43, 41)},
    13: {},
}


def mark(labels, p):
    # Nothing above 23 can occur in an unchanged seven-adic tail row.
    if p > 23:
        return frozenset()
    if p < 11:
        return labels
    return frozenset(label | {p} for label in labels)


def builder(depth, core=CORE):
    # For the new tail row, the 7-coordinate is shifted by two fixed digits
    # outside this builder. Its exponent before the shift starts at zero.
    assert set(depth) <= set(core)

    def bands(p):
        d = depth.get(p, 0)
        return [(1, p**i, d - i) for i in range(d + 1)] + [(p-1, 1, None)]

    @lru_cache(None)
    def basic(axes):
        if not axes:
            return [(0, ()), (SCALE, ())]
        out = [(INF, None)] * (LIMIT + 1)
        for p in axes:
            sub = basic(tuple(q for q in axes if q != p))
            cur = [(0, ())]
            for stride, multiple, _ in bands(p):
                end = min(LIMIT, len(cur)-1 + (len(sub)-1)//stride)
                new = [(INF, None)] * (end + 1)
                for j in range(min(end, (len(sub)-1)//stride)+1):
                    cost = multiple * sub[j*stride][0] // stride
                    for k in range(min(len(cur), end-j+1)):
                        v = cur[k][0] + cost
                        if v < new[k+j][0]:
                            new[k+j] = (v, cur[k][1] + (j,))
                cur = new
            for k, (v, ns) in enumerate(cur):
                if v < out[k][0]:
                    out[k] = (v, (p, ns))
        return [entry for entry in out if entry[1] is not None]

    def mixed(helpers):
        return core + tuple(p for p in helpers if p <= 31)

    @lru_cache(None)
    def free(helpers, k):
        old = basic(mixed(helpers))
        best = (old[k][0] if k < len(old) else INF, None)
        if k:
            for p in helpers:
                rest = tuple(q for q in helpers if q != p)
                for j in range(1, min(k, LIMIT//(p-1)) + 1):
                    child = free(rest, (p-1)*j)[0]
                    if child == INF:
                        continue
                    v = free(rest, k-j)[0] + child // (p-1)
                    if v < best[0]:
                        best = v, (p, j)
        return best

    @lru_cache(None)
    def replay(axes, k, is_free):
        if not k:
            return F(0), 0, frozenset()
        if is_free:
            v, plan = free(axes, k)
            if plan is None:
                return replay(mixed(axes), k, False)
            p, j = plan
            pieces = [(1, 1, 0, k-j), (p-1, 1, None, j)]
        elif not axes:
            assert k == 1
            return F(1), 1, frozenset({frozenset()})
        else:
            v, (p, ns) = basic(axes)[k]
            pieces = [(*band, n) for band, n in zip(bands(p), ns)]
        assert p in axes and sum(n for _, _, _, n in pieces) == k
        dig = depth.get(p, 0)
        assert {d for _, _, d, _ in pieces} == set(range(dig+1)) | {None}
        rest = tuple(q for q in axes if q != p)
        total, leaves, supports = F(0), 0, frozenset()
        for stride, multiple, d, n in pieces:
            if d is None:
                assert (stride, multiple) == (p-1, 1)
            else:
                assert (stride, multiple) == (1, p**(dig-d))
            price, count, labels = replay(rest, n * stride, is_free)
            total += multiple * price / stride
            leaves += count
            if p == 7 and d == 1 and 11 in core:
                labels = frozenset(s | {"7=1"} for s in labels)
            supports |= mark(labels, p) if d != 0 else labels
        assert total * SCALE == v
        return total, leaves, supports

    def node(q, helpers, children):
        assert set(children) <= set(helpers) and len(children) < q-1
        assert not set(core).intersection(helpers + (q,))
        assert len(set(helpers) | {q}) == len(helpers)+1
        rest = tuple(p for p in helpers if p not in children)
        price, count, labels = replay(rest, q-1, True)
        price /= q-1
        if not children:
            return price, count, mark(labels, q)
        direct, number, also = replay(rest, q-1-len(children), True)
        price += direct
        count += number
        labels |= also
        assert all(not set(children).intersection(s) for s in labels)
        available = set(helpers)
        for p, grandchildren in children.items():
            available.remove(p)
            sub, n, used = node(p, tuple(sorted(available | {q})),
                                dict.fromkeys(grandchildren, ()))
            assert all(p in s for s in used)
            assert all(not set(children).difference(available | {p}).intersection(s) for s in used)
            price += sub
            count += n
            labels |= used
        return price / q, count, mark(labels, q)

    return node


def main():
    rates = {}
    total_leaves = 0
    for ternary in (False, True):
        node = builder({2: 2, 3: int(ternary), 5: 1, 7: 1, 11: 1})
        for i, q in enumerate(PRIORITY):
            if (q == 23) != ternary:
                continue
            helpers = tuple(sorted(PRIORITY[i+1:] + EXTRA))
            r, count, small = node(q, helpers, PLANS[q])
            assert all(next(p for p in PRIORITY if p in s) == q for s in small)
            print(q, r, float(r), count, [s for s in small if 11 not in s], flush=True)
            assert all(11 in s or s == frozenset({13, 17, 23, "7=1"})
                       for s in small)
            rates[q] = r
            total_leaves += count

    # From verify_density_six_grid.py: seven direct inputs of total 21/2,
    # with the price-4 piece of relative mass 1/3 replaced by the row for 23.
    assert rates[13] == F(83, 32)
    r = (F(21, 2) + (rates[23]-4)/3 + rates[19] + rates[17] + rates[13] + F(95, 40)) / 11
    previous = F(109857312090681348714379769, 106548468978139865284608000)
    old_r = F(113914077907786718450333, 58543114823153772134400)
    tail_core = (2, 3, 5, 7)
    tail13 = builder({2: 2, 3: 1, 5: 1}, tail_core)
    a, ca, sa = tail13(13, (17, 19, 23), {19: (23,), 17: (23,)})
    tail17 = builder({2: 2, 3: 1, 5: 1, 7: 3}, tail_core)
    b, cb, sb = tail17(17, (19, 23), {23: (), 19: ()})
    assert all(min(s) == 13 for s in sa)
    assert all(min(s) == 17 for s in sb)
    assert sa.isdisjoint(sb)
    # These two rows replace only the first two tail rows. Neither has
    # prime factors >23. In the first row v_7>=2 excludes the exceptional
    # head support, and 13 is absent altogether in rows 17 and 19.
    print("tail", a, ca, b, cb)
    old_a = F(1159129, 539136)
    old_b = F(3658199, 1292544)
    total = previous + (r-old_r) / 140 + (a-old_a) / 2940 + (b-old_b) / 20580
    assert total == (F(83, 80) - (F(11, 4) - r) / 140
                     - ((4-a)/3 + (4-b)/21 + (4-F(301801, 90288))/45) / 980)
    assert total_leaves == 6940525 and (ca, cb) == (1248, 420)
    assert (a, b) == (F(8188370251, 3831100416), F(914299, 323136))
    assert r == F(448288070308124319903320516727371, 230736493631906405866505502720000)
    assert total == F(33305453706094663183093562140791371, 32303109108466896821310770380800000)
    assert total < F(103103, 100000) < previous
    print("parameter families", total_leaves, "relative", r, float(r))
    print("bound", total, float(total), "gain", float(previous-total))


if __name__ == "__main__":
    main()
