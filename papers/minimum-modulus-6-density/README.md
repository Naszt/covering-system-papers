# An Upper Bound on the Density Sum of Covering Systems with Minimum Modulus 6

English | [简体中文](README_CN.md)

Chunyin Zhao, Jiachen Bi · [doi:10.5281/zenodo.25119897](https://doi.org/10.5281/zenodo.25119897)

[PDF](minimum-modulus-6-density.pdf) · [Chinese version, p. 16](minimum-modulus-6-density.pdf#page=16) · [TeX source](minimum-modulus-6-density.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

The sum of reciprocal moduli $\rho(\mathcal C)=\sum_i 1/m_i$ is the average covering multiplicity over one period. We construct a finite distinct covering system of the integers with minimum modulus exactly $6$ and $\rho(\mathcal C)<1.030933078776$.

With primes only up to $11$ the recursive part has sum $20819/20160$. After further rearrangements its sum rounded upwards to fifteen decimal places is $1.030933078775084$. Lemma 1 covers the tail cylinders using fresh primes at additional cost below $8\cdot10^{-13}$.

## Verification

Run from the repository root with Python 3.10 or later and assertions enabled. The [combined checker](../../verifier/checks/minimum_modulus_6/verify_all.py) uses only the standard library and checks branch tables, exponent restrictions and replacement costs with exact arithmetic. Lemma 1 proves pointwise coverage without enumerating all completed classes.

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_all.py
~~~

## Where to find the result in the September 6, 2026 manuscript

The archived manuscript records the value $4979/4800$. After the archive we refined Jiachen Bi’s six-exit construction by redistributing overlap and reusing auxiliary primes at different depths. Ten placements for the value $4979/4800$ still need to be identified in the historical material. The present proof starts from an explicit construction of sum $17/16$ and is independent of those placements.

- Small minimum moduli and the historical value for minimum modulus six. [Page 11](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=11>)
- Diagrams for an earlier arrangement with excess density $53/960$. [Pages 12–13](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=12>)

[Back to results](../../README.md#main-results) · [Archive and verification](../../2026-09-06/README.md)
