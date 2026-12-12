"""Build a finite distinct cover over F_3[x] and count its actual classes."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import prod


# A,B,C; three quadratics; then eight cubics in the order used in the proof.
DEG = (1,) * 3 + (2,) * 3 + (3,) * 8
H = (1, 0, 1)
Q = (3, 4, 5)
PAIR = ((0, 0, 1, 0, 2), (2, 0, 0, 1, 1), (1, 1, 2, 1, 0))


@dataclass(frozen=True)
class Part:
    word: tuple = ()
    exit: int | None = None


ROOT = Part()


def strip_ray(word, repeat):
    while word and word[-1] == repeat:
        word = word[:-1]
    return word


def cap(p, word):
    if p >= 3:
        assert not word
        return 2 if p in Q else 1
    ray = strip_ray(word, 2)
    return {(): 5, (0,): 6, (1,): 7, (2, H[p]): 8}[ray]


def limits(p, part, cutoff=cap):
    n = len(part.word)
    return (n, n) if part.exit is None else (n + 1, cutoff(p, part.word))


def size(row, cutoff=cap):
    return prod(b - a + 1 for a, b in (limits(p, v, cutoff) for p, v in row.items()))


def attach(rows, p, part):
    assert all(p not in row for row in rows)
    return [row | {p: part} for row in rows] if part != ROOT else rows


def arrow(p, word, digits, inputs):
    assert len(digits) == len(inputs)
    return [r for j, family in zip(digits, inputs)
            for r in attach(family, p, Part(word, j))]


def pairs_and_triple():
    native = []
    outer = []
    for q, (u, a, v, b, w) in zip(Q, PAIR):
        # The pure v tail already covers all exits b of depth at least three.
        native.extend(({u: Part((2,), a), v: Part((b,))},
                       {u: Part((), a), v: Part((2, b))}))
        unit, x, y = [{}], [{u: Part((a,))}], [{v: Part((b,))}]
        xy = [x[0] | y[0]]
        dx = arrow(u, (a,), (0, 1), (unit, y))
        dy = arrow(v, (b,), (0, 1), (unit, x))
        wy = arrow(w, (), (0, 1), (unit, y))
        bank = [y, wy, x, xy, dx, dy, arrow(w, (), (0, 1), (x, xy)),
                arrow(w, (), (0, 1), (dx, dy))]
        for family in bank:
            check_input(family, x[0] | y[0])
        for family in bank[:2]:
            check_input(family, y[0])
        outer += arrow(q, (), range(8), bank)
    native.append({p: Part((), j) for p, j in enumerate((0, 1, 0))})
    native += [{p: Part((2, 2), j)} for p, j in enumerate(H)]
    return native, outer


def low_bank(target):
    options = []
    for part in target:
        vals = [Part(part.word[:j]) for j in range(len(part.word) + 1)]
        if part.exit is not None:
            vals.append(part)
        options.append(vals)

    def ancestors(coords):
        return [[{p: v for p, v in zip(coords, vals) if v != ROOT}]
                for vals in product(*(options[p] for p in coords))]

    bank = ancestors((0, 1, 2))
    for p, part in enumerate(target):
        if part.exit is None:
            others = ancestors([i for i in range(3) if i != p])
            bank.extend(arrow(p, part.word, (0, 1), others[j:j+2])
                        for j in range(0, len(others) - 1, 2))
    return bank


def check_input(rows, target, restricted=False):
    """Exact exit test on the target. Every tested word is an ancestor or a single exit."""
    masks = {(1 << len(rows)) - 1}
    for p in sorted(set().union(*(r.keys() for r in rows))):
        part = target.get(p, ROOT)
        digits = range(2 if restricted and p in Q else 0, 3**DEG[p] - 1)
        exit_masks = [0 for _ in digits]
        for i, r in enumerate(rows):
            v = r.get(p, ROOT)
            if v.exit is None:
                assert v.word == part.word[:len(v.word)]
                matches = digits
            elif part.exit is not None:
                assert v == part
                matches = digits
            else:
                assert v.word == part.word
                matches = [v.exit] if v.exit in digits else []
            for j in matches:
                exit_masks[j - digits.start] |= 1 << i
        masks = {m & e for m in masks for e in set(exit_masks)}
    assert 0 not in masks


def targets():
    shallow = [Part((h,)) for h in H]
    deep = [Part((2, h)) for h in H]
    for j in (0, 1):
        yield [Part((H[0],), j), *shallow[1:]], True, None
    for i in range(3):
        yield [deep[p] if p == i else shallow[p] for p in range(3)], False, None
    for i in range(3):
        yield [Part((), H[p]) if p == i else deep[p] for p in range(3)], False, i


def cubic_modules():
    rows = []
    for t, (target, restricted, single_exit_axis) in enumerate(targets(), start=6):
        bank = low_bank(target)
        counts = [len(bank)]
        digits = tuple(range(2 if restricted else 0, 8))
        for q in Q:
            width = len(digits)
            bank += [arrow(q, (), digits, bank[j:j+width])
                     for j in range(0, len(bank)-width+1, width)]
            counts.append(len(bank))
        expected = ([18, 21, 24, 28] if restricted else
                    [20, 22, 24, 27] if single_exit_axis is None else [24, 27, 30, 33])
        assert counts == expected
        usable = [family for family in bank if all(family)]
        assert len(usable) == len(bank) - 1
        usable.sort(key=lambda family: sum(map(size, family)))
        for family in usable[:26]:
            check_input(family, dict(enumerate(target)), restricted)
        rows += arrow(t, (), range(26), usable[:26])
    return rows


def guards():
    rows = [{p: Part((8, 8))} for p in Q]
    rows += [{p: Part((26,))} for p in range(6, 14)]
    for u, _, p, _, _ in PAIR:
        h = H[p]
        for j in range(3):
            rows.append({p: Part((2,) * (j + 3)), u: Part((j,))})
        for v in ((0,), (1,), (2, h)):
            rows.append({p: Part(v + (2,) * (cap(p, v) - len(v)))})
    return rows


def check_partition():
    uncovered = [point for point in product(range(2), repeat=3)
                 if all((point[u], point[v]) != (a, b) for u,a,v,b,_ in PAIR)
                 and point != (0, 1, 0)]
    assert uncovered == [H]
    assert all(H[v] == b for _, _, v, b, _ in PAIR)
    cases = list(targets())
    for depths in product((1, 2), repeat=3):
        for j in (0, 1):
            actual = [Part((h,) if d == 1 else (2, h)) for h, d in zip(H, depths)]
            if depths == (1, 1, 1):
                assert cases[j][0] == [Part((H[0],), j), *actual[1:]]
            elif depths.count(2) == 1:
                assert cases[2 + depths.index(2)][0] == actual
            else:
                assert any(all(v == w or v == Part((), H[p])
                               for p, (v, w) in enumerate(zip(t, actual)))
                           for t, _, _ in cases[5:])


def inspect(rows, degrees=DEG, cutoff=cap):
    groups = defaultdict(list)
    total = 0
    minimum, maximum = 1000, 0
    for row in rows:
        support = tuple(sorted(row))
        box = tuple(limits(p, row[p], cutoff) for p in support)
        for p, (a, b) in zip(support, box):
            assert 1 <= a <= b
            part = row[p]
            assert all(0 <= d < 3**degrees[p] for d in part.word)
            assert part.exit is None or 0 <= part.exit < 3**degrees[p]-1
        groups[support].append(box)
        minimum = min(minimum, sum(degrees[p]*a for p,(a,_) in zip(support,box)))
        maximum = max(maximum, sum(degrees[p]*b for p,(_,b) in zip(support,box)))
        total += size(row, cutoff)
    for boxes in groups.values():
        for x, y in combinations(boxes, 2):
            assert any(b < c or d < a for (a,b),(c,d) in zip(x,y))
    return total, minimum, maximum


def check_finite_union(rows, degrees=DEG, cutoff=cap):
    """Check the union on the actual CRT quotient, merging equal sets of live rows."""
    finished = []
    masks = []
    lcm_degree = 0
    for p, e in enumerate(degrees):
        groups = defaultdict(int)
        for j, row in enumerate(rows):
            groups[row.get(p, ROOT)] |= 1 << j
        depth = max(limits(p, part, cutoff)[1] for part in groups)
        lcm_degree += e * depth
        # Each trie edge is one actual local digit. Outside the listed children
        # the set of matching rows stays constant down to the maximum depth.
        prefix_bits = defaultdict(int)
        children = defaultdict(set)
        for part, bits in groups.items():
            words = [part.word] if part.exit is None else [
                part.word + (3**e-1,) * n + (part.exit,)
                for n in range(cutoff(p, part.word) - len(part.word))]
            for word in words:
                prefix_bits[word] |= bits
                for j, digit in enumerate(word):
                    children[word[:j]].add(digit)
        cells = set()
        stack = [((), 0)]
        while stack:
            word, inherited = stack.pop()
            mask = inherited | prefix_bits[word]
            if len(children[word]) < 3**e:
                cells.add(mask)
            stack.extend((word + (d,), mask) for d in children[word])
        masks.append(cells)
        finished.append(sum(1 << j for j, row in enumerate(rows) if max(row) < p))
    finished.append((1 << len(rows))-1)

    @cache
    def covered(p, live):
        if live & finished[p]:
            return True
        if not live:
            return False
        return all(covered(p+1, subset) for subset in {live & m for m in masks[p]})

    assert covered(0, (1 << len(rows))-1)
    return lcm_degree


def remove_contained(stages, degrees=DEG, cutoff=cap, *, retained=None):
    """Expand the finite list. Discard a class only if a retained ancestor covers it."""
    terms = []
    used_moduli = set()
    for stage, rows in enumerate(stages):
        for row in rows:
            options = []
            for p, e in enumerate(degrees):
                v = row.get(p, ROOT)
                options.append([v.word] if v.exit is None else [
                    v.word + (3**e-1,) * n + (v.exit,)
                    for n in range(cutoff(p, v.word) - len(v.word))])
            for words in product(*options):
                modulus = tuple(map(len, words))
                assert modulus not in used_moduli
                used_moduli.add(modulus)
                terms.append((sum(e*a for e,a in zip(degrees, modulus)), stage, words))
    owners = [defaultdict(int) for _ in degrees]
    counts = [0] * len(stages)
    kept = 0
    degree_range = []
    max_depths = [0] * len(degrees)
    for degree, stage, words in sorted(terms):
        ancestors = (1 << kept) - 1
        for p, word in enumerate(words):
            bits = 0
            for j in range(len(word)+1):
                bits |= owners[p].get(word[:j], 0)
            ancestors &= bits
            if not ancestors:
                break
        if ancestors:
            continue
        for p, word in enumerate(words):
            owners[p][word] |= 1 << kept
            max_depths[p] = max(max_depths[p], len(word))
        if retained is not None:
            retained.append((stage, words))
        kept += 1
        counts[stage] += 1
        degree_range.append(degree)
    return counts, (degree_range[0], degree_range[-1]), sum(e*a for e,a in zip(degrees, max_depths))


def export_boxes(path, retained):
    """Use one coordinate per irreducible, in the order of Section 6."""
    names = "A B C Q1 Q2 Q3 T1 T2 T3 T4 T5 T6 T7 T8".split()
    axes = " ".join(f"{name}={3**d}" for name, d in zip(names, DEG))
    with open(path, "x", encoding="ascii") as stream:
        print("axes:", axes, file=stream)
        print("cover:", file=stream)
        # Close tails first, then add the linear, quadratic and cubic layers.
        ordered = sorted(retained, key=lambda item: ((item[0] + 1) % 4, item[1][::-1]))
        for i, (_, words) in enumerate(ordered):
            fields = [f"{name}:[{','.join(map(str, word))}]"
                      for name, word in zip(names, words) if word]
            print((" + " if i else "") + "box{" + ", ".join(fields) + "}", file=stream)


def main(box_file=None):
    check_partition()
    native, quadratic = pairs_and_triple()
    cubic = cubic_modules()
    close = guards()
    rows = native + quadratic + cubic + close
    total, lo, hi = inspect(rows)
    assert (total, lo, hi, len(close)) == (8158, 3, 22, 29)
    lcm_degree = check_finite_union(rows)
    print("Classes by stage:", [sum(map(size, part)) for part in (native, quadratic, cubic, close)])
    print("Total:", total, "degree range:", lo, hi)
    print("Prime factors by degree:", dict(sorted(Counter(DEG).items())))
    print(f"All 3^{lcm_degree} CRT residues covered")
    retained = [] if box_file else None
    reduced = remove_contained([native, quadratic, cubic, close], retained=retained)
    assert reduced == ([136, 642, 6223, 29], (3, 22), 60)
    print("After removing contained classes:", sum(reduced[0]), reduced)
    if box_file:
        export_boxes(box_file, retained)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-box", metavar="FILE", help="write the 7030 retained classes to a new Box file")
    main(parser.parse_args().export_box)
