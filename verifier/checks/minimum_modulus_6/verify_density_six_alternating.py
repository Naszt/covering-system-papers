"""Two-step ternary recurrence for sigma(6), with all geometric tails."""
from fractions import Fraction as F
from itertools import product

from verify_density_six_grid import COLS, TERNARY, STAR, WEIGHTS
from verify_density_six_levels import U, CORE, fixed_inputs, mass
from verify_density_six_mixed import builder
from verify_density_six_weighted_arrows import Axis


def transfer():
    # A pair of layers always starts with six tables. The second time
    # they are the six descendants 10,11,12,20,21,22 of table 5.
    def pair(pending, roots, whole):
        def fill(available, entries):
            seen = set()
            cost = F(0)
            for (i, w), x, j in entries:
                key = x is STAR, j
                assert key not in seen
                seen.add(key)
                block = {(i, w, a) for a in (COLS if x is STAR else [x])}
                assert block <= available
                available -= block
                cost += F(WEIGHTS[j] * len(block), 4)
            return available, cost

        def below(root, j):
            i, w = root
            return i, w+(j,)

        even = [(roots[j], STAR, j) for j in TERNARY]
        even += [(roots[3], j, j) for j in TERNARY]
        left, c0 = fill(pending, even)
        assert len(left) == 9
        next_level = {(i, w+(j,), a) for i, w, a in left for j in TERNARY}
        odd = [(below(roots[3], j), 3, j) for j in TERNARY]
        odd += [(below(roots[i], j), STAR, x) for x, (i, j) in
                enumerate(whole)]
        assert [e for e in even+odd if e[-1] == 3] == [odd[-1]]
        rest, c1 = fill(next_level.copy(), odd)
        cut = odd[-1][0]
        assert fill(next_level, odd[:-1])[0] == rest | {(*cut, a) for a in COLS}
        assert (c0, c1) == (5, 9)
        return rest, cut

    start = set(product(range(6), [()], COLS))
    rest, head = pair(start, [(i, ()) for i in range(6)],
                      [(4, 0), (4, 2), (5, 0), (4, 1)])
    assert rest == set(product([5], [(1,), (2,)], COLS))
    roots = [(5, (a, b)) for a in (1, 2) for b in TERNARY]
    expanded = {(i, w+(j,), x) for i, w, x in rest for j in TERNARY}
    again, cut = pair(expanded, roots, [(4, 0), (4, 1), (4, 2), (5, 0)])
    assert head == (4, (1,))
    assert cut == (5, (2, 2, 0))
    assert again == {(5, (2, 2)+w, x) for i, w, x in rest}
    assert (5 + F(9, 3)) / (1-F(1, 9)) == 9
    assert F(1, 3) / (1-F(1, 9)) == F(3, 8)


def target(d, n):
    return U | {7: Axis((6,)*(d-1) + (4 if n == 0 else 5,)),
                3: Axis((2,)*(2*n) + (1 if n == 0 else 0,))}


def row(q, d, n, helpers, children, shift=False):
    t = target(d, n)
    assert mass(t) == F(1, 20*7**d*3**(2*n+1))
    depths = {p: len(axis.word) for p, axis in t.items()}
    if shift:
        assert q == 13 and d == 2
        del depths[7]
    price, count, used = builder(depths, CORE)(q, helpers, children)
    assert all(min(s) == q and s <= set(helpers) | {q} for s in used)
    print(q, d, n, price, count)
    return (4 - price)*mass(t), price, used


def small(limit):
    cuts = ((11, 1, 0), (13, 2, 0), (17, 1, 1), (19, 3, 0))
    result, support = F(83, 80), set()
    for q, d, n in cuts:
        if q > limit:
            continue
        h = tuple(p for p, _, _ in cuts if q < p <= limit)
        saving, price, used = row(q, d, n, h, dict.fromkeys(h[::-1], ()))
        assert support.isdisjoint(used)
        support.update(used)
        result -= saving
    print("through", limit, result, float(result))
    return result


def long_version():
    # The head and the first two rows are from verify_density_six_mixed.
    r = F(448288070308124319903320516727371, 230736493631906405866505502720000)
    sa, a, la = row(13, 2, 0, (17, 19, 23), {19: (23,), 17: (23,)}, True)
    sb, b, lb = row(17, 3, 0, (19, 23), {23: (), 19: ()})
    sc, c, lc = row(19, 2, 1, (23,), {23: ()})
    assert (a, b, c) == (F(8188370251, 3831100416), F(914299, 323136), F(301801, 90288))
    assert len(la | lb | lc) == len(la) + len(lb) + len(lc)
    # The only old head support avoiding 11 and primes above 23 is
    # {13,17,23} with v_7 = 1. The 13 row has a fixed prefix of length 2.
    assert lc == {frozenset({19}), frozenset({19, 23})}
    assert all(13 not in s for s in lb | lc)
    total = F(83, 80) - (F(11, 4)-r)/140 - sa - sb - sc
    old = F(33305453706094663183093562140791371, 32303109108466896821310770380800000)
    assert old - total == (4-c)*(F(1, 27)-F(1, 45))/980 == F(59351, 5972551200)
    assert total == F(33305132700587218287720669964407371, 32303109108466896821310770380800000)
    assert total < F(103102, 100000)
    print("through 67", total, float(total))


if __name__ == "__main__":
    transfer()
    fixed_inputs(target(1, 0), CORE, 10, F(475, 24))
    assert small(11) == F(20819, 20160)
    assert small(13) == F(9610759, 9313920)
    assert small(17) == F(5994976859, 5811886080)
    assert small(19) == F(12839391139543, 12449059983360)
    long_version()
