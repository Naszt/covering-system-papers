"""Finite degree-two construction using only the three linear primes of F_3[x]."""

from itertools import product

from verify_f3_degree_three import Part, check_finite_union, inspect, remove_contained, size, strip_ray


def cap(p, word):
    return {(): 10, (0,): 11, (1,): 12}[strip_ray(word, 2)]


def main():
    group = [Part((j,)) for j in range(2)]
    star = Part((2,), 0)
    primary = [{p: Part((2,), 1)} for p in range(3)]
    pairs = [(0, 0, 1, 0), (0, 1, 2, 0), (1, 1, 2, 1)]
    for p, i, r, j in pairs:
        primary += [{p: x, r: y} for x, y in
                    ((group[i], group[j]), (group[i], star), (star, group[j]))]
    remainder = [point for point in product(range(3), repeat=3) if all(
        (point[p], point[r]) not in ((i, j), (i, 2), (2, j)) for p,i,r,j in pairs)]
    assert remainder == [(0, 1, 0), (1, 0, 1), (2, 2, 2)]
    primary.extend(dict(enumerate(parts)) for parts in (
        (group[0], group[1], group[0]),
        (Part((1,), 0), group[0], group[1]),
        (group[1], Part((0,), 0), group[1]),
        (Part((1,), 1), Part((0,), 1), group[1]),
        (star, star, star)))
    guards = []
    for p in range(3):
        r = (p+1) % 3
        priority = [(2,2), (2,0)]
        words = priority + [w for w in product(range(3), repeat=2) if w not in priority]
        for j, word in enumerate(words):
            guards.append({p: Part((2,) * (2+j)), r: Part(word)})
        for i in range(2):
            guards.append({p: Part((i,) + (2,) * (cap(p, (i,))-1))})
    rows = primary + guards
    n, lo, hi = inspect(rows, (1,1,1), cap)
    lcm_degree = check_finite_union(rows, (1,1,1), cap)
    print("Core and guards:", sum(size(r, cap) for r in primary), len(guards))
    print("Total:", n, "degree range:", lo, hi)
    print(f"All 3^{lcm_degree} CRT residues covered")
    reduced = remove_contained([primary, guards], (1,1,1), cap)
    assert (n, lo, hi, lcm_degree) == (978, 2, 30, 36)
    assert reduced == ([220, 30], (2, 24), 36)
    print("After removing contained classes:", sum(reduced[0]), reduced)


if __name__ == "__main__":
    main()
