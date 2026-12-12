# The Minimum Gap Between Moduli in Integer Covering Systems

English | [简体中文](README_CN.md)

Chunyin Zhao · [doi:10.5281/zenodo.25118010](https://doi.org/10.5281/zenodo.25118010)

[PDF](minimum-modulus-gap.pdf) · [Chinese version, p. 10](minimum-modulus-gap.pdf#page=10) · [TeX source](minimum-modulus-gap.tex)

We studied this gap problem and obtained both bounds after the September 6, 2026 archive.

Let $\mathcal C$ be a finite covering of the integers by classes $a_i+n_i\mathbb Z$, with $1<n_1<\cdots<n_k$. Write

$$
\Delta(\mathcal C)=\min_{1\le i<k}(n_{i+1}-n_i),\qquad
G_{\mathbb Z}=\max_{\mathcal C}\Delta(\mathcal C).
$$

**Theorem.** $6\le G_{\mathbb Z}\le36$. Arbitrary prime powers are allowed.

## Two constructions with gap six

Place the three nontrivial layers of a fourfold cover in the three ternary branches, then add an outer binary split.

$$
\begin{aligned}
2\Bigl(1,\,3\Bigl(&2^\uparrow,\,3^\uparrow,\\
&5^\uparrow(1,2^\uparrow,3^\uparrow,0)\\
&{}+7^\uparrow(1,2^\uparrow,3^\uparrow,5_3^\uparrow,
5_3^\uparrow2^\uparrow,5_3^\uparrow3^\uparrow)
\Bigr)\Bigr).
\end{aligned}
$$

Complete the three branches separately with primes $11,13,17$, retaining the inner moduli $2,3$. Let $m$ range over the inner moduli of the three finite covers. The resulting moduli are $2$ and $6m$, including $12$ and $18$.

Two binary splits give four branches, one of which can be covered directly.

$$
\begin{aligned}
2\Bigl(1,\,2\Bigl(&2(1,2^\uparrow),\\
&2\Bigl(3^\uparrow,\,5^\uparrow(1,2^\uparrow,3^\uparrow,0)\\
&\qquad{}+7^\uparrow(1,2^\uparrow,3^\uparrow,5_3^\uparrow,
5_3^\uparrow2^\uparrow,5_3^\uparrow3^\uparrow)
\Bigr)\Bigr)\Bigr).
\end{aligned}
$$

The moduli are now $2,8$ and $8m$. Only $2$ and $8$ differ by six. Every other pair differs by at least eight. Adjusting the first few moduli to achieve a gap of seven remains a challenge.

## Upper bound on the minimum gap

Suppose consecutive moduli differ by at least $37$. If modulus $2$ occurs, translate its class to the odd integers and write $x=2y$ on the complement. Let $r$ be the smallest original modulus among the remaining classes meeting the even integers. The projected period is $n/\gcd(n,2)$. We impose the gap condition on the original moduli throughout.

For moduli composed of small primes, a recurrence maximizes the total weight subject to the gap condition. We group the other moduli by largest prime factor and apply distortion estimates. When modulus $2$ occurs, we pair complementary divisors and subtract overlaps with the first effective class. Including all powers and the infinite tails gives the following upper bounds on the probability of the covered set.

$$
\begin{array}{ll|r}
2 & \text{Case} & \text{Upper bound}\\ \hline
\text{Absent} & 3\ \text{absent} & 0.930425819434\\
\text{Absent} & 3\ \text{present} & 0.995590586965\\
\text{Present} & r=40 & 0.998505478286\\
\text{Present} & r\ne40 & 0.990649450104
\end{array}
$$

Every bound is strictly below one, contradicting coverage. The exact maximum remains open.

[Verifier for the upper bound](../../verifier/checks/verify_gap37.py)

Compile `minimum-modulus-gap.tex` twice with XeLaTeX in this directory. Run the command below from the repository root with Python, NumPy and Numba. The default check uses stored block totals and prime-layer bounds. Add `--recompute` to regenerate all blocks, paired deductions and prime layers as described in Appendix A.

~~~text
python -B verifier/checks/verify_gap37.py
~~~

[Back to results over the integers](../../README.md#results-over-the-integers)
