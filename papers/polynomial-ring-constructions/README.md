# Covering Systems with Large Minimum Degrees over Finite Fields

English | [简体中文](README_CN.md)

Chunyin Zhao, Jiachen Bi · [doi:10.5281/zenodo.25118373](https://doi.org/10.5281/zenodo.25118373)

[PDF](polynomial-ring-constructions.pdf) · [Chinese version, p. 31](polynomial-ring-constructions.pdf#page=31) · [TeX source](polynomial-ring-constructions.tex)

Compile the TeX source twice with XeLaTeX in this directory to build the bilingual PDF.

We construct finite covering systems of $\mathbb F_q[x]$ with pairwise distinct nonconstant monic moduli. For $q=2,3,4,5$, the minimum degrees of the moduli are $8,3,1,1$, respectively. The numbers of moduli attaining these degrees are $103,5,1,3$, respectively.

Let $D_q$ be the largest attainable minimum degree. Combining the constructions with the bounds in §8 for arbitrary irreducible factors and powers gives

$$
8\le D_2\le19,\qquad 3\le D_3\le8,\qquad
1\le D_4\le5,\qquad 1\le D_5\le3.
$$

A binary cover attaining minimum degree $19$ must have at least $3611$ degree-$19$ moduli with factors of degree at most $11$, including at least $1511$ with factors of degree at most nine. [Upper bound checker](../../verifier/checks/verify_degree_credits.py)

[Reproduce the small-field constructions](../../verifier/README.md#polynomial-rings)

The [Lean proof for the binary field](../../verifier/leanF2/BinaryCover.lean) establishes a finite cover by distinct monic moduli of minimum degree eight, with every irreducible factor of degree at most nine. The stronger count of $103$ moduli of degree eight remains outside this formalization. See the [replay instructions](../../verifier/leanF2/README.md).

## Where to find the result in the September 6, 2026 manuscript

The binary degree-eight construction, the ternary construction with only five cubic moduli and the explicit bounds in §8 were obtained after the archive.

- Overview of the results for the four fields. [Page 2](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=2>)
- Constructions in polynomial rings. [Pages 19–24](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=19>)
- The degree-seven recipe over the binary field. [Pages 23–24](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=23>)

[Back to results](../../README.md#main-results) · [Archive and verification](../../2026-09-06/README.md)
