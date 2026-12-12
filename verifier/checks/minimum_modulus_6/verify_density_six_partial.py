"""Partial replacement inside an eleven-adic input, with 23 used at two depths."""
from fractions import Fraction as F

from verify_density_six_levels import CORE, U, check, construct, mass
from verify_density_six_nested import layer
from verify_density_six_five_patches import check_depths, exit_index
from verify_density_six_weighted_arrows import Axis

AXES = CORE + (11,)
UPPER = U | {11: Axis((10, 9))}
PRIMES = (13, 29, 31, 37, 41, 43, 47)


def shifted_batch(k, helpers):
    # Prefix all 11-words in this batch by (10,9). Compute before the shift:
    # both leaf mass and target mass acquire the factor 1/121.
    families = construct(U, helpers, k, core=AXES)
    rows = [row for family in families for row in family]
    axes = AXES + helpers
    check_depths(rows, axes)
    return sum(check(family, U, axes) for family in families)


def second(q, helpers, children):
    # This function handles paths which have not fixed a prime above 31.
    # Child primes above 31 separate the two families even at v_11=1.
    assert q <= 31 and q not in helpers
    assert set(children) <= set(helpers) and len(children) < q - 1
    remaining = tuple(p for p in helpers if p not in children)
    total = shifted_batch(q - 1, remaining) / (q - 1)
    total += shifted_batch(q - 1 - len(children), remaining)
    available = list(helpers)
    for p, grandchildren in children.items():
        available.remove(p)
        extra = tuple(sorted(available + [q]))
        next_nodes = dict.fromkeys(grandchildren, ())
        if p > 31:
            price, _, labels = layer(UPPER, AXES, p, extra, next_nodes)
            assert all(p in label for label in labels)
        else:
            price = second(p, extra, next_nodes)
        total += price
    return total / q


def main():
    # Choose the original P5 from the six direct inputs on 7_5.
    # Its root-binary term is 3_1^up 5_0 5_0^up. Cut both first exits.
    target = U | {3: Axis((1,)), 5: Axis((0, 0))}
    assert exit_index(3, Axis((), 1), target[3]) == 0
    assert exit_index(5, Axis((0,), 0), target[5]) == 0
    assert mass(target) == mass(U) / 15
    first, count, labels = layer(target, CORE, 23, (13, 29, 31), {31: (), 29: ()})
    assert all(23 in label and label <= {13, 23, 29, 31} for label in labels)
    print("first", first, float(first), count, flush=True)
    late = second(23, PRIMES, {37: (47, 43, 41), 31: (47, 43, 41), 29: (47, 43, 41)})
    print("second", late, float(late), flush=True)

    # Verified in section 10.3 by verify_density_six_nested.py.
    old = F(28496389152624447463648093433, 27626495885046265070223360000)
    old_late = F(2068820941553836189, 472000087260979200)
    total = old - (4 - first) * mass(target) / 11 + (late - old_late) * mass(UPPER)
    print("bound", total, float(total))
    assert total == F(199473760886787172940642350223, 193385471195323855491563520000)
    assert total < F(1031483, 1000000) < old


if __name__ == "__main__":
    main()
