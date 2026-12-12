"""A price-five cut in the fourteen direct inputs at U 11_8 in the 17-row."""
from fractions import Fraction as F
from unittest.mock import patch

import verify_density_six_mixed as mix
from verify_density_six_levels import B, CORE, U, Y, check, check_depths, fixed_inputs, mass
from verify_density_six_thirteen import small_support
from verify_density_six_weighted_arrows import Axis, ROOT, arrow, attach

TARGET = U | {11: Axis((8,))}
PLAN = {
    47: (67, 61, 59, 53, 43, 41),
    43: (67, 61, 59, 53, 41),
    41: (61, 59, 53),
    37: (59, 53),
}
OLD_ROW = F(161012062141981369388329913, 53472942065056198164480000)


def fourteen():
    # Assemble the twelve inputs from section 7.1, this time at digit 8.
    deeper = Axis((0, 0), 0)
    binary = [[{2: a}] for a in (B, deeper, Axis((0,)), ROOT)]
    six = [attach(f, 5, Y) for f in binary] + [arrow(binary, 5, Y.word), binary[0]]
    v = [attach(f, 7, U[7]) for f in six] + [arrow(six, 7, U[7].word),
                                            attach(binary[1], 7, U[7])]
    pairs = [(0, 1), (2, 3), (5, 7), (4, 6)]
    batch = v[:7] + [arrow([v[i], v[j]], 3) for i, j in pairs]
    twelve = [attach(f, 11, TARGET[11]) for f in batch]
    ten = fixed_inputs(U, CORE, 10, F(95, 4))
    twelve.append(arrow(ten, 11, TARGET[11].word))
    assert sum(check(f, TARGET, mix.CORE) for f in twelve) == F(249, 8)

    # V_7 has only occurred under a positive 3-exponent at v_11=1.
    inputs = twelve + [attach(v[7], 11, TARGET[11]), arrow(twelve, 13)]
    axes = mix.CORE + (13,)
    assert len(inputs) == 14
    flat = [leaf for f in inputs for leaf in f]
    check_depths(flat, axes)
    assert all(leaf[11].depths()[0] >= 1 for leaf in flat)
    direct = sum(check(f, TARGET, axes) for f in inputs)
    assert direct == F(289, 8) + F(83, 32) == F(1239, 32)
    # Replace only the very first 3_0 of the ninth (zero-based) input.
    assert inputs[9] == [{2: binary_axis, 3: Axis((), i), 7: U[7], 11: TARGET[11]}
                         for i, binary_axis in enumerate((B, deeper))]
    cut = TARGET | {17: Axis((9,)), 3: Axis((0,))}
    deleted = [inputs[9][0] | {3: cut[3], 17: cut[17]}]
    assert check(deleted, cut, mix.CORE + (17,)) == 5
    assert mass(TARGET) == F(1, 1540) and mass(cut) == F(1, 78540)
    print("direct", direct, len(flat), "cut", mass(cut), flush=True)
    return direct, cut


def original_row(direct):
    # Re-evaluate the old row and each of its unchanged delegates.
    node = mix.builder({p: len(a.word) for p, a in TARGET.items()})
    helpers = (13, 23) + mix.EXTRA
    old, count, labels = node(17, helpers, mix.PLANS[17])
    assert old == OLD_ROW and count == 1741474
    assert all(17 in s and 19 not in s for s in labels)
    assert tuple(mix.PLANS[17]) == (29, 23)
    subtotal = F()
    available = set(helpers)
    for p, sub in mix.PLANS[17].items():
        available.remove(p)
        h = tuple(sorted(available | {17}))
        value, size, used = node(p, h, dict.fromkeys(sub, ()))
        assert all(p in s for s in used)
        if p == 29:
            assert value == F(690648971571979224436171, 136759442621627105280000)
        else:
            assert 29 not in h
            assert value == F(3230939771543662430299, 774745610910695424000)
        subtotal += value
        print("unchanged", p, value, size, flush=True)

    # With no delegates node() denotes the full arrow (sixteen inputs / 16).
    prior, _, _ = node(17, tuple(sorted(available)), {})
    assert prior == F(4975254062685076939, 1531117808123904000)
    assert (direct + subtotal + prior) / 17 == old
    after, size, used = node(17, (13,), {})
    assert after == F(8371, 2560)
    assert all(11 in s and 17 in s for s in used)
    print("tail", prior, after, size, flush=True)
    return prior, after, subtotal


def replacement(cut):
    # First make the 17-coordinate free, then prefix digit 9.
    assert cut[17] == Axis((9,))
    depths = {p: len(a.word) for p, a in cut.items() if p != 17}
    core = mix.CORE + (17,)
    h = (13,) + mix.EXTRA[2:]
    assert not set((19, 23, 29)).intersection(core + h)
    rate, count, labels = mix.builder(depths, core)(31, h, PLAN)
    assert (rate, count) == (F(7175932552568019051245827, 1637507529021393469440000),
                             663946)
    assert all(31 in s for s in labels)
    # No seven-tail row has both 17 and 31. For supports above 31
    # membership in the two required primes follows from the prefixes.
    assert all(not {17, 31} <= h for h in ({13, 17, 19, 23, 29},
                                           {17, 19, 23}, {19, 23, 29, 31}))
    print("replacement", rate, count, flush=True)
    return rate


def main():
    direct, cut = fourteen()
    with patch.object(mix, "mark", small_support):
        before, after, subtotal = original_row(direct)
        rate = replacement(cut)
    base = F(22369215111840485725474425781989648587587,
             21696755288511405239350885552666705920000)
    extra = mass(TARGET) * (after-before)/17
    saving = mass(cut) * (5-rate)
    assert saving > extra > 0
    updated = (direct+(rate-5)/3 + subtotal + after)/17
    total = base + extra - saving
    assert total == base + mass(TARGET)*(updated-OLD_ROW)
    assert total == F(1901370222220752065445472534531092244828319,
                      1844224199523469445344825271976670003200000)
    assert total < F(1030987, 1000000) < base
    print("17 row", updated, float(updated))
    print("extra", extra, "net saving", base-total, float(base-total))
    print("bound", total, float(total))
    return base,total


if __name__ == "__main__":
    start_cost, end_cost = main()
