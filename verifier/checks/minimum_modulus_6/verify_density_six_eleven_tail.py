"""Free the 13-exponent zero for a second use of 29 under 11_{10,8}."""
from fractions import Fraction as F
from unittest.mock import patch

import verify_density_six_mixed as mix
from verify_density_six_levels import CORE, U, Axis, ROOT, fixed_inputs, check, mass
from verify_density_six_thirteen import small_support, thirteen

PAIR = {
    31: {53: (67, 61, 59), 47: (67, 61, 59), 43: (67, 61, 59),
         41: (61, 59), 37: (61, 59), 29: ()},
    29: {47: (67, 61, 59, 53), 43: (61, 59, 53),
         41: (61, 59, 53), 37: (59, 53)},
}
LAST = {47: (67, 61, 59, 53), 43: (61, 59, 53), 41: (61, 59, 53),
        37: (59, 53), 31: (53,)}


def pair_cost():
    # Left-prefixing the fixed 13 digit increments every exponent by one.
    cuts = thirteen()
    value = F()
    for i, (q, plan) in enumerate(PAIR.items()):
        axes = mix.CORE+(13,)
        depths = {p: len(cuts[i][p].word) for p in axes}
        assert cuts[i][13] == Axis((9,))
        del depths[13]
        node = mix.builder(depths, axes)
        helpers = tuple(p for p in mix.EXTRA if p not in tuple(PAIR)[:i+1])
        price, count, labels = node(q, helpers, plan)
        assert all(next(p for p in PAIR if p in s) == q for s in labels)
        low = {s | {13} for s in labels if 11 not in s}
        # The only seven-tail row with 13 has v7 >= 2 and no 31.
        assert all(31 in s or "7=1" in s for s in low)
        print("shifted pair", q, price, count, low)
        value += price
    assert value == F(5822640373396105155956990935799, 652353296994999520171130880000)
    return value


def eleven_tail():
    ten = fixed_inputs(U, CORE, 10, F(95, 4))
    assert len(ten[8]) == 2
    f = ten[8][0]
    assert f.get(5, ROOT) == ROOT and f[3] == Axis((), 0)
    # Peel off the first node of the exit below the recursive digit 10.
    t = U | {11: Axis((10, 8)), 3: Axis((0,))}
    removed = [f | {11: t[11], 3: t[3]}]
    assert check(removed, t, mix.CORE) == 5
    assert mass(t) == F(1, 50820)
    node = mix.builder({p: len(t[p].word) for p in mix.CORE})
    helpers = mix.EXTRA[1:]
    assert not set((13, 17, 19, 23)).intersection(mix.CORE + helpers + (29,))
    rate, count, labels = node(29, helpers, LAST)
    assert all(29 in s for s in labels)
    assert rate == F(2889781980711149817351947699, 615427638674527849218048000)
    print("new node", rate, count)
    return (5-rate)*mass(t)


def main():
    prior = F(111846579627264367165402724542552074050639,
              108483776442557026196754427763333529600000)
    old_pair = F(4801273653133220284379325469, 1071187679794744696504320000)
    old_pair += F(57740094837867951397989923, 13235002982247910735872000)
    with patch.object(mix, "mark", small_support):
        extra = (pair_cost()-old_pair)/60060
        gain = eleven_tail()
    assert gain > extra > 0
    bound = prior + extra - gain
    assert bound == F(22369215111840485725474425781989648587587,
                      21696755288511405239350885552666705920000)
    assert bound < F(1030994, 1000000)
    print("extra", float(extra), "saving", float(gain), "net", float(gain-extra))
    print("bound", bound, float(bound))
    return prior,bound


if __name__ == "__main__":
    start_cost, end_cost = main()
