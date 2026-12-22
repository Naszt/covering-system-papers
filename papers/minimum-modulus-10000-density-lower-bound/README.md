# A Density Lower Bound for Covering Systems with Minimum Modulus at Least 10,000

English | [简体中文](README_CN.md)

Chunyin Zhao · [doi:10.5281/zenodo.25537312](https://doi.org/10.5281/zenodo.25537312)

[PDF](minimum-modulus-10000-density-lower-bound.pdf) · [Chinese version, p. 9](minimum-modulus-10000-density-lower-bound.pdf#page=9) · [TeX source](minimum-modulus-10000-density-lower-bound.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

Every finite covering system of the integers with distinct moduli all at least $10000$ has reciprocal sum greater than $2.1096$. More precisely, $\inf_{k\ge10000}\rho(k)>2.10962138$.

Here $\rho(k)$ is the infimum for minimum modulus exactly $k$, with $\inf\varnothing=+\infty$. Arbitrary prime powers and redundant classes are allowed. The bound does not imply existence.

We first bound the covered probability under a distorted measure using all admissible moduli. At each comparison point we allocate the possible deduction according to divisor counts. A modulus $m$ present in the cover adds back at most $0.115/m$, so the total correction is controlled by the reciprocal sum.

## Verification

Run from the repository root with Python 3.10 or later and GCC supporting C++17, OpenMP and unsigned __int128. Keep assertions enabled in both languages.

~~~sh
python -B verifier/checks/minimum_modulus_10000_density/check.py
~~~

The [driver](../../verifier/checks/minimum_modulus_10000_density/check.py) checks the SHA-256 digest of the [parameter table](../../verifier/checks/minimum_modulus_10000_density/deltas_final.txt) from [Iqbal’s covering_90a](https://github.com/abdulrahimiqbal/verified-world-records/tree/dff144873dda1618c5ab75ef59016c7622393479/examples/covering_90a), builds three executables in a temporary directory, verifies their integer outputs and combines the bounds using exact fractions.
