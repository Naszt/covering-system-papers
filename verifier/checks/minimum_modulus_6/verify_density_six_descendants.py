"""Improve the first assigned node above 31 on each eligible path.

Use only integer arithmetic on the common denominator inside an input
table. The prices of assigned nodes are Fractions. The two recursions
below are the old (through 67) and new (through 109) rules, respectively.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod

from verify_density_six_mixed import CORE, PRIORITY, EXTRA, PLANS
from verify_density_six_eleven_tail import PAIR, LAST
from verify_density_six_seventeen import PLAN
from verify_density_six_seven_cost import P37, P41, P43

LIMIT = 108
PRIMES = tuple(p for p in range(2, LIMIT+2)
               if all(p % i for i in range(2, isqrt(p)+1)))
EXTEND = tuple(p for p in PRIMES if p > 67)
SCALE = prod(p-1 for p in PRIMES)
INF = 10**110
# Number of selected nodes, floor of 10^12 times the improvement in each row.
EXPECTED = {
    "top19": (9, 1124965), "top17": (5, 767999), "top23": (8, 979826),
    "pair31": (5, 433578), "pair29": (4, 225992), "tail29": (5, 322173),
    "inside17": (4, 155749), "E1": (1, 49212), "E2": (1, 41977),
    "E3": (1, 49040), "E4": (1, 4820),
}


def merge(a, b, stride, weight, limit):
    """Allocate j groups of stride inputs to the new exponent range."""
    end = min(limit+1, len(a)+(len(b)-1)//stride)
    out = [INF]*end
    for j in range(min(end, (len(b)-1)//stride+1)):
        v = weight*b[j*stride]
        assert v % stride == 0
        v //= stride
        for i in range(min(len(a), end-j)):
            if a[i]+v < out[i+j]:
                out[i+j] = a[i]+v
    assert max(out) < INF
    return out


def bank_solver(depths, core, limit, old):
    assert set(depths) <= set(core) and max(core) <= 31

    @lru_cache(None)
    def bank(axes):
        if not axes:
            return [0, SCALE]
        allowed = axes
        if axes[-1] > 31:
            # J from section 5.1 allows any free axis. Taking j = 0
            # for every large axis also includes the initial F table.
            if old:
                allowed = tuple(p for p in axes if p not in core)
            else:
                allowed = tuple(p for p in axes if p > 31)[:2]
        best = [INF]*(limit+1)
        for p in allowed:
            sub = bank(tuple(a for a in axes if a != p))
            f = sub
            for i in range(1, depths.get(p, 0)+1):
                f = merge(f, sub, 1, p**i, limit)
            f = merge(f, sub, p-1, 1, limit)
            for k, v in enumerate(f):
                if v < best[k]:
                    best[k] = v
        while best[-1] == INF:
            best.pop()
        return best

    return bank


def heads():
    base = {2: 2, 3: 1, 5: 1, 7: 1, 11: 1}
    for i, q in enumerate(PRIORITY[:-1]):
        yield ("top"+str(q), base | {3: int(q == 23)}, CORE, q,
               tuple(sorted(PRIORITY[i+1:]+EXTRA)), PLANS[q], 1540*(3 if q == 23 else 1))
    for i, (q, plan) in enumerate(PAIR.items()):
        h = tuple(x for x in EXTRA if x not in tuple(PAIR)[:i+1])
        yield "pair"+str(q), base, CORE+(13,), q, h, plan, 60060
    yield "tail29", base | {11: 2}, CORE, 29, EXTRA[1:], LAST, 50820
    yield "inside17", base, CORE+(17,), 31, (13,)+EXTRA[2:], PLAN, 78540
    yield "E1", base | {17: 1}, CORE+(17,), 37, (13,)+EXTRA[3:], P37, 4620*289
    yield "E2", base | {17: 1}, CORE+(17,19), 37, (13,)+EXTRA[3:], P37, 4620*323
    yield "E3", base | {19: 1}, CORE+(19,), 41, (13,17)+EXTRA[4:], P41, 4620*361
    yield "E4", base | {17: 1, 19: 1}, CORE+(17,19), 43, (13,)+EXTRA[5:], P43, 4620*6137


def frontier(q, h, plan):
    """Select disjoint subtrees, with a fixed prime factor > 31.

    The final factor in each tuple is the reciprocal of the path mass
    within the parent row. An assigned digit has mass 1/q, not 1/(q-1).
    """
    if q > 31:
        yield q, h, plan, 1
        return
    left = set(h)
    for r, child in plan.items():
        left.remove(r)
        aux = tuple(sorted(left | {q}))
        if r > 31:
            yield r, aux, child, q
        else:
            more = set(aux)
            for s in child:
                more.remove(s)
                if s > 31:
                    yield s, tuple(sorted(more | {r})), (), q*r


def get_rate(bank, core, q, h, children, child_rate):
    assert not set(core).intersection(h+(q,))
    assert len(set(h+(q,))) == len(h)+1
    assert set(core+h+(q,)) <= set(PRIMES) and h == tuple(sorted(h))
    assert len(children) < q-1 and set(children) <= set(h)
    rest = tuple(p for p in h if p not in children)
    costs = bank(core+rest)
    if len(costs) < q:
        return F(INF)
    rate = F(costs[q-1], (q-1)*SCALE)
    if not children:
        return rate
    rate += F(costs[q-1-len(children)], SCALE)
    available = set(h)
    for p in children:
        available.remove(p)
        rate += child_rate(p, tuple(sorted(available | {q})))
    return rate/q


def change(d, core, rows):
    before = bank_solver(d, core, 66, True)
    after = bank_solver(d, core, LIMIT, False)

    def previous(q, h, children=()):
        def sub(p, t):
            return previous(p, t, children[p] if isinstance(children, dict) else ())
        return get_rate(before, core, q, h, children, sub)

    @lru_cache(None)
    def attempt(q, h, layers):
        def sub(p, t):
            assert layers > 0 and p > q
            return attempt(p, t, layers-1)[0]
        higher = tuple(p for p in h if p > q)
        cap = min(len(higher), 5+layers) if layers else 0
        options = [(get_rate(after, core, q, h, higher[:j][::-1], sub), j)
                   for j in range(cap+1)]
        return min(options)

    @lru_cache(None)
    def extend(q, h, levels):
        # Keep the first assignment and let each selected child replan.
        price, j = attempt(q, h, 2)
        if not levels or not j:
            return price
        children = tuple(p for p in h if p > q)[:j][::-1]
        value = get_rate(after, core, q, h, children, lambda p, t: extend(p, t, levels-1))
        assert value <= price
        return value

    for name, q, h, plan, den in rows:
        gain = F(0)
        count = passed = 0
        for r, aux, child, fac in frontier(q, h, plan):
            assert r > 31 and max(aux) <= 67
            ref = previous(r, aux, child)
            assert 1 <= ref < INF
            alt = extend(r, aux+EXTEND, 2)
            assert 1 <= alt < INF
            count += 1
            if alt < ref:
                gain += (ref-alt)/(den*fac)
                passed += 1
        assert passed == count and (count, gain*10**12 // 1) == EXPECTED[name]
        print(name, passed, count, gain*10**12 // 1, float(gain), flush=True)
        yield gain
    extend.cache_clear()
    attempt.cache_clear()
    before.cache_clear()
    after.cache_clear()


def main():
    groups = {}
    for name, d, core, q, h, plan, den in heads():
        groups.setdefault((tuple(sorted(d.items())), core), []).append((name, q, h, plan, den))
    assert tuple(q for q in PRIMES if 29 <= q <= 67) == EXTRA
    gain = sum(g for (d, core), rows in groups.items() for g in change(dict(d), core, rows))
    initial = F(6630877607281746453594723020947095128215005988649,
                6431604644368332571248349343074870245929779200000)
    total = initial-gain
    assert total == F(1029862510092369733140573348715378439623044956167012472327341979521716151939653596279,
                      998916823955984307619210671821770629246860850015439345992434958902515917127680000000)
    assert total < F(1030979243, 10**9)
    print("gain", gain, float(gain))
    print("bound", total, float(total))
    return initial,total


if __name__ == "__main__":
    start_cost, end_cost = main()
