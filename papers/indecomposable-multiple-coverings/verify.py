"""Verify the 38 classes directly from the two tables in example-38.md."""

import re
from collections import Counter
from math import gcd, lcm, prod
from pathlib import Path


def classes(text):
    def modulus(factors):
        terms = (term.strip().split("^") for term in factors.split(r"\cdot"))
        return prod(int(p) ** (int(exponent[0]) if exponent else 1)
                    for p, *exponent in terms)

    return [(int(a), modulus(factors))
            for a, factors in re.findall(
                r"(\d+)\s*\+\s*(\d+(?:\^\d+)?(?:\s*\\cdot\s*\d+(?:\^\d+)?)*)\s*\\mathbb Z",
                text,
            )]


def rows_after(text, header):
    lines = iter(text.split(header, 1)[1].splitlines()[1:])
    next(lines)  # Markdown table separator
    for line in lines:
        if not line.startswith("|"):
            break
        yield [classes(cell) for cell in line.strip("|").split("|")]


def read_construction():
    text = Path(__file__).with_name("example-38.md").read_text(encoding="utf-8")
    definition = next(line for line in text.splitlines() if line.startswith(r"0+2\mathbb Z,\quad"))
    family_a = classes(definition)
    family_b, holes_b = [], []
    for whole, _, exits, holes in rows_after(text, "| 整支收入"):
        family_b.extend(whole + exits)
        holes_b.extend(holes)

    family_c, repaired = set(), []
    for holes, *columns in rows_after(text, "| 待补的类"):
        assert len(columns) == 5 and all(len(column) == 1 for column in columns)
        for j, [(a, m)] in enumerate(columns):
            d, remainder = divmod(m, 5)
            assert remainder == 0 and gcd(d, 5) == 1 and a % 5 == j
            for h, n in holes:
                assert n % d == 0 and (h - a) % d == 0
            family_c.add((a, m))
        repaired.extend(holes)
    assert repaired == [(5, 16), *holes_b]
    return family_a, family_b, sorted(family_c), holes_b


def hits(x, family):
    return {m for a, m in family if x % m == a}


def main():
    a, b, c, holes_b = read_construction()
    family = a + b + c
    moduli = {m for _, m in family}
    assert (len(a), len(b), len(c)) == (4, 15, 19)
    assert len(moduli) == len(family) and min(moduli) > 1
    assert all(0 <= r < m for r, m in family)
    period = lcm(*moduli)
    assert period == 6480 and all(period % n == 0 for _, n in holes_b)
    witnesses = {0: {2, 5}, 2: {2, 3}, 5: {3, 5}}
    for x, pair in witnesses.items():
        assert hits(x, family) == pair

    histogram, essential = Counter(), set()
    for x in range(period):
        a_hits, b_hits = hits(x, a), hits(x, b)
        b_gaps = sum(x % n == h for h, n in holes_b)
        assert len(a_hits) + (x % 16 == 5) == 1
        assert len(b_hits) + b_gaps == 1
        assert a_hits or b_hits
        all_hits = a_hits | b_hits | hits(x, c)
        histogram[len(all_hits)] += 1
        if len(all_hits) == 2:
            essential.update(all_hits)

    assert histogram == {2: 3759, 3: 2506, 4: 215}
    assert essential == moduli
    print(f"{len(moduli)} distinct moduli; period {period}; multiplicities {dict(sorted(histogram.items()))}")
    print(f"Witness pairs at 0, 2, 5: {', '.join(str(sorted(pair)) for pair in witnesses.values())}")
    print(f"Classes containing a point of multiplicity two: {len(essential)}/{len(family)}")


if __name__ == "__main__":
    main()
