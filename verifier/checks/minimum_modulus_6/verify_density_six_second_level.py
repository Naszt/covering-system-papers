"""Cut price 7, 10 and 14 leaves in five small children under 17 and 19."""
from fractions import Fraction as F
from functools import lru_cache
from unittest.mock import patch

import verify_density_six_mixed as mix
from verify_density_six_branch_cost import construct
from verify_density_six_descendants import (
    CORE, LIMIT, PLANS, PRIMES, SCALE, bank_solver, get_rate, heads,
)
from verify_density_six_levels import B, U, Y, check, check_depths, mass
from verify_density_six_thirteen import small_support
from verify_density_six_weighted_arrows import Axis, ROOT

# Each row: outer q, child p, direct rate, modified subnodes (input, prime),
# then relative rates of p's original and restricted full arrows.
ROWS = [
    (17, 29, F(9408943, 84480), ((15, 47), (10, 53)),
     F(2957635566551, 525074694144), F(13358383, 2365440)),
    (17, 23, F(35719, 512), ((15, 43),),
     F(372521, 84480), F(372521, 84480)),
    (19, 31, F(51111619, 430080), ((15, 53), (10, 59)),
     F(63178225238077, 11557350604800), F(872969257, 159667200)),
    (19, 29, F(1744991, 15360), ((15, 47), (10, 53)),
     F(2251871, 430080), F(2251871, 430080)),
    (19, 23, F(374993, 5120), ((15, 43), (16, 47)),
     F(1139569, 276480), F(1139569, 276480)),
]
BASE = F(1029862510092369733140573348715378439623044956167012472327341979521716151939653596279,
         998916823955984307619210671821770629246860850015439345992434958902515917127680000000)
UNITS = (1523003, 300809, 1055275, 1907373, 592151)


def price(depths, core, r, aux):
    # Same V_2 as verify_density_six_descendants.change, on a new input.
    bank = bank_solver(depths, core, LIMIT, False)

    @lru_cache(None)
    def look(q, h, t):
        large = tuple(p for p in h if p > q)
        limit = min(len(large), 5+t) if t else 0

        def sub(p, a):
            assert t and p > q
            return look(p, a, t-1)[0]

        return min((get_rate(bank, core, q, h, large[:j][::-1], sub), j)
                   for j in range(limit+1))

    @lru_cache(None)
    def refine(q, h, t):
        baseline, j = look(q, h, 2)
        if not t or not j:
            return baseline
        children = tuple(p for p in h if p > q)[:j][::-1]
        cost = get_rate(bank, core, q, h, children, lambda p, a: refine(p, a, t-1))
        assert cost <= baseline
        return cost

    v = refine(r, aux, 2)
    bank.cache_clear()
    look.cache_clear()
    refine.cache_clear()
    return v


def no_tail_collision(s):
    # Every label here already contains q,p. The seven-tail rows have
    # supports <= {13,17,19,23,29}, {17,19,23}, {19,23,29,31}.
    if 11 in s:
        return
    support = s - {"7=1"}
    assert not support <= {17, 19, 23}
    if support <= {13, 17, 19, 23, 29} or support <= {19, 23, 29, 31}:
        assert "7=1" in s


def direct(q, p, k, t, small, target_price):
    axes = CORE + small
    batch = construct(t, (), k, core=axes)
    leaves = [row for f in batch for row in f]
    check_depths(leaves, axes)
    assert len(batch) == k
    assert sum(check(f, t, axes) for f in batch) == target_price
    for a in leaves:
        s = {q, p} | {x for x in axes if x >= 11 and a[x] != ROOT}
        if a[7].depths() == (1, 1):
            s.add("7=1")
        no_tail_collision(s)
    print("direct", q, p, k, target_price, len(leaves), flush=True)
    return batch


def peel(batch, j, base, q, p):
    # Specify both parent digits. Only the first digit of the indicated
    # ternary or quinary exit is removed; the binary arrow is taken whole.
    if p == 23:
        digit = 16-j
        a = B if j == 15 else Axis(B.word, 0)
        item = {2: a, 3: Axis((), digit), 5: Y}
        clipped = {3: Axis((digit,))}
        rate = 7
    elif j == 10:
        item = {2: Axis((0,)), 3: Axis((), 1), 7: U[7]}
        clipped = {3: Axis((1,))}
        rate = 10
    else:
        assert j == 15
        item = {2: Axis((0,)), 5: Axis(Y.word, 1)}
        clipped = {5: Axis((0, 1))}
        rate = 14
    item[11] = base[11]
    rows = [{a: x for a, x in row.items() if x != ROOT} for row in batch[j]]
    assert rows.count(item) == 1
    prefix = {q: base[q], p: Axis((j,))}
    cut = base | clipped | prefix
    assert check([item | clipped | prefix], cut, tuple(sorted(cut))) == rate
    assert mass(cut) == F(1, 1540*q*p*(5 if rate == 14 else 3))
    return cut, rate


def main():
    old = bank_solver({2: 2, 3: 0, 5: 1, 7: 1, 11: 1}, CORE, 66, True)
    node = mix.builder({2: 2, 3: 0, 5: 1, 7: 1, 11: 1})
    initial = {q: aux for _, _, _, q, aux, _, _ in heads() if q in (17, 19)}
    savings = F()
    for (q, p, subtotal, changes, h0, h1), units in zip(ROWS, UNITS, strict=True):
        position = tuple(PLANS[q]).index(p)
        parent_digit = q-1-len(PLANS[q])+position
        t = U | {11: Axis((8 if q == 17 else 7,))}
        base = t | {q: Axis((parent_digit,))}
        removed = set(tuple(PLANS[q])[:position+1])
        delegated = set(PLANS[q][p])
        rest = (set(initial[q]) | {q}) - removed - delegated
        small = tuple(sorted(r for r in rest if r <= 31))
        k = p-1-len(delegated)
        assert F(old(CORE+tuple(sorted(rest)))[k], SCALE) == subtotal
        batch = direct(q, p, k, t, small, subtotal)
        with patch.object(mix, "mark", small_support):
            assert node(p, tuple(sorted(rest)), {})[0] == h0
            tail, _, labels = node(p, small, {})
            assert tail == h1
            for s in labels:
                no_tail_collision(s | {q})
        gain = (h0-h1)/(1540*q*p)
        assert gain <= 0
        used = set()
        for j, r in changes:
            cut, rate = peel(batch, j, base, q, p)
            depths = {a: len(x.word) for a, x in cut.items()}
            assert depths.pop(q) == depths.pop(p) == 1
            core = CORE + (q, p)
            aux = tuple(x for x in small if x != q) + tuple(x for x in PRIMES if x > r)
            assert r > 31 and r in rest
            assert (set(aux) | {r}).isdisjoint(removed | delegated | used)
            assert q == 19 or 19 not in aux
            used.add(r)
            new = price(depths, core, r, aux)
            assert 1 <= new < rate
            gain += (rate-new)*mass(cut)
            print("cut", j, r, rate, float(new), new*10**9//1, flush=True)
        assert gain > 0
        assert gain*10**12//1 == units
        print("net", q, p, gain*10**12//1, float(gain), flush=True)
        savings += gain
    total = BASE-savings
    assert total == F(44776397274110627451210557669905917054025571205637115405645012845089336839662238401,
                      43431166258955839461704811818337853445515689131106058521410215604457213788160000000)
    assert total < F(1030973864, 10**9)
    print("gain", float(savings), savings*10**12//1)
    print("total", total, float(total))
    return BASE,total


if __name__ == "__main__":
    start_cost, end_cost = main()
