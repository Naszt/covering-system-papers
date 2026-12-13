# A Lower Bound on the Density Sum of Covering Systems with Minimum Modulus 6

English | [简体中文](README_CN.md)

Chunyin Zhao · [doi:10.5281/zenodo.25142662](https://doi.org/10.5281/zenodo.25142662)

[PDF](minimum-modulus-6-density-lower-bound.pdf) · [Chinese version, p. 12](minimum-modulus-6-density-lower-bound.pdf#page=12) · [TeX source](minimum-modulus-6-density-lower-bound.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

This lower bound was obtained on 13 December 2026, after the archive.

Let $\rho(6)$ be the infimum of the density sums of finite distinct covering systems of the integers with minimum modulus exactly $6$. We prove $\rho(6)>1.00250048$. The same uniform bound holds whenever the minimum modulus is at least $5$.

Let $\mathcal C$ be a finite distinct covering system of the integers. Arbitrary prime powers are allowed. Put $R=\sum_i1/m_i-1$. Retain only classes with moduli of the form $2^a3^b$. Let $\Delta$ be the uncovered density and $R_3$ the sum of the densities of the retained classes minus the density of their union.

**Theorem.** $12.488195(R-R_3)>\Delta/8-0.00002349$.

For minimum modulus at least $5$, the classes with moduli that are powers of $2$ or powers of $3$ give $\Delta\ge1/4-3R_3$. Together with the [construction for minimum modulus 6](../minimum-modulus-6-density/README.md), this yields

$$
1.00250048<1+\frac{1/32-0.00002349}{12.488195}
\le \rho(6)<1.030933078776.
$$

The [verifier](../../verifier/checks/verify_density_lower_bound.py) uses only the Python standard library. Run the following command from the repository root. It checks the resampling parameters, block sums and infinite tail bound using integer and rational arithmetic.

~~~sh
python -B verifier/checks/verify_density_lower_bound.py
~~~

[Results over the integers](../../README.md#results-over-the-integers)
