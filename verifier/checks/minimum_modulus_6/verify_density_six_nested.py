"""Nested fixed-node replacements in the minimum-modulus-six construction."""
from fractions import Fraction as F

from verify_density_six_branch_cost import construct
from verify_density_six_five_patches import check_depths, exit_index
from verify_density_six_levels import B, CORE, EXTRA, U, check, mass, support
from verify_density_six_weighted_arrows import Axis, ROOT

# Each entry lists the first-level nodes handed to another prime, in order.
# A child with no further replacements uses an ordinary full arrow.
HEAD = {
    19: {31: (47, 43, 41, 37), 29: (43, 41, 37), 23: (37,)},
    17: {29: (43, 41, 37, 31), 23: (37, 31)},
    23: {37: (47, 43, 41), 31: (43, 41), 29: (43, 41)},
    13: {},
}
TAIL = {
    13: (4, ROOT, (19, 17)),
    17: (5, Axis((1,)), (23, 19)),
    19: (5, Axis((2, 1)), (23,)),
}


def layer(target, core, q, helpers, children):
    """Return relative cost, leaf count and supports after prefixing q."""
    assert q not in core + helpers and len(set(helpers)) == len(helpers)
    assert set(children) <= set(helpers) and len(children) < q - 1
    remaining = tuple(p for p in helpers if p not in children)
    axes = core + remaining
    labels = set()
    leaf_count = 0

    def batch(k):
        nonlocal leaf_count
        inputs = construct(target, remaining, k, core=core)
        rows = [row for family in inputs for row in family]
        check_depths(rows, axes)
        leaf_count += len(rows)
        labels.update(support(row) | {q} for row in rows)
        return sum(check(family, target, axes) for family in inputs)

    # With no detached children, combine the first node and all later
    # repetitions into one arrow so the leaf count agrees with its expansion.
    full = batch(q - 1) / (q - 1)
    if not children:
        return full, leaf_count, labels
    total = batch(q - 1 - len(children)) + full
    available = list(helpers)
    for p, grandchildren in children.items():
        available.remove(p)
        # A fixed first digit on q lets this child use q again below it.
        child_helpers = tuple(sorted(available + [q]))
        price, count, child_labels = layer(
            target, core, p, child_helpers, dict.fromkeys(grandchildren, ())
        )
        shifted = {label | {q} for label in child_labels}
        assert all(p in label for label in shifted)
        assert labels.isdisjoint(shifted)
        labels.update(shifted)
        leaf_count += count
        total += price
    return total / q, leaf_count, labels


def bound(limit):
    labels = set()
    head = {}
    priority = tuple(q for q in HEAD if q <= limit)
    for i, q in enumerate(priority):
        children = HEAD[q] if limit == 47 else {}
        word = {19: (7,), 17: (8,), 23: (10, 9), 13: (9,)}[q]
        target = U | {11: Axis(word)}
        helpers = tuple(sorted(priority[i+1:] + tuple(p for p in EXTRA if p <= limit)))
        price, count, used = layer(target, CORE + (11,), q, helpers, children)
        assert all(next(p for p in priority if p in label) == q for label in used)
        assert labels.isdisjoint(used)
        labels.update(used)
        head[q] = price
        print("head", q, count, price, float(price), flush=True)

    # C7, C9 and C10 are the verified direct blocks from section 9.2.
    first = F(75, 4) if limit == 13 else F(21, 2)
    relative = (first + sum(head[q] for q in priority if q != 23)) / 11
    if 23 in head:
        relative += (F(75, 4) + head[23] + F(95, 40)) / 121
    else:
        relative += F(95, 40) / 11
    savings = F(0)
    for q, (j, ternary, helpers) in TAIL.items():
        if q > limit:
            continue
        helpers = tuple(p for p in helpers if p <= limit)
        target = {2: B, 3: ternary, 5: Axis((0, 0)), 7: Axis((6, j))}
        assert exit_index(7, Axis((), j), target[7]) == 1
        assert exit_index(5, Axis((0,), 0), target[5]) == 0
        assert exit_index(3, ROOT if j == 4 else Axis((), 1), ternary) == {
            13: None, 17: 0, 19: 1
        }[q]
        price, count, used = layer(target, CORE, q, helpers, dict.fromkeys(helpers, ()))
        assert all(min(label) == q for label in used)
        assert labels.isdisjoint(used)
        print("tail", q, count, price, float(price), flush=True)
        labels.update(used)
        savings += (4 - price) * mass(target)

    total = F(83, 80) - (F(11, 4) - relative) * mass(U) - savings
    print("relative", relative, float(relative))
    print("savings", savings)
    print("bound", limit, total, float(total), flush=True)
    return total


if __name__ == "__main__":
    assert bound(13) == F(161977, 156800)
    assert bound(19) == F(3058658885647, 2964061900800)
    result = bound(47)
    assert result == F(28496389152624447463648093433, 27626495885046265070223360000)
    assert result < F(103149, 100000)
