# Covering Multiplicity over Polynomial Rings over Finite Fields

English | [简体中文](README_CN.md)

Chunyin Zhao · [doi:10.5281/zenodo.25176611](https://doi.org/10.5281/zenodo.25176611)

[PDF](polynomial-ring-multiplicity.pdf) · [Chinese version, p. 14](polynomial-ring-multiplicity.pdf#page=14) · [TeX source](polynomial-ring-multiplicity.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

Let $r_q$ be the largest $r$ for which a finite family of residue classes with distinct monic nonconstant moduli covers every polynomial in $\mathbb F_q[x]$ at least $r$ times.

$$
\begin{array}{c|rrrrrr}
q&2&3&4&5&7&8\\ \hline
\mathrm{Lower}&6&3&2&1&0&0\\
\mathrm{Upper}&11&5&3&2&1&1
\end{array}
$$

For $q=7,8$, the existence of a cover remains open.

Moduli of equal degree and arbitrary prime powers are allowed. An $r$-fold cover need not split into $r$ covers. Allowing the unit modulus once increases $r_q$ by exactly one.

Each of the four arrow expressions leaves a modulus unused. The [self-completion theorem and its multiplicity corollary](../abstract-covering-system-framework/README.md) give finite covers on the original coordinates.

With one extra coordinate for simultaneous truncation, the constructions for $q=2,3,4$ use $102884241$, $436237359$ and $52017532$ classes, respectively. For $q=5$, the same truncation gives a cover with $96362$ classes. See also the [construction with $17194$ classes](../polynomial-ring-constructions/README.md).

Distortion bounds the expected multiplicity for $q=2,3,4,7,8$. For $q=5$, a three-fold cover would force a comparison quantity to be at least $3.0308171875$ by overlaps among classes whose moduli split into linear factors. The same quantity is at most $3.030792$.

## Verification

Run these commands from the repository root to check the finite constructions, the expectation bounds and the exclusion of three-fold covers for $q=5$, respectively. Use Python 3.10 or later. The third command also requires g++ with C++17 and signed 128-bit integer support.

~~~sh
python -B verifier/checks/polynomial_multiplicity/fq_multicover.py
python -B verifier/checks/polynomial_multiplicity/verify_pointwise_multiplicity.py
python -B verifier/checks/polynomial_multiplicity/verify_f5_three_exclusion.py
~~~

[Results over integral domains](../../README.md#results-over-integral-domains)
