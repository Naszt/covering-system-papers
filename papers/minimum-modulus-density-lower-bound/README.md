# Density Bounds for Covering Systems with Small Minimum Moduli

English | [简体中文](README_CN.md)

Chunyin Zhao · [doi:10.5281/zenodo.25453156](https://doi.org/10.5281/zenodo.25453156)

[PDF](minimum-modulus-density-lower-bound.pdf) · [Chinese version, p. 17](minimum-modulus-density-lower-bound.pdf#page=17) · [TeX source](minimum-modulus-density-lower-bound.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

Let $\rho(k)$ be the infimum of the sum of reciprocal moduli over finite covering systems of the integers with distinct moduli and minimum modulus exactly $k$. We allow arbitrary prime powers.

**Theorem 1.** For each of the eight values below, $\rho(k)>b_k$.

$$
\begin{array}{c|cccc}
k&5&8&9&10\\ \hline
b_k&1.01270163&1.00563089&1.00563258&1.00620846\\[3pt]
k&12&14&15&16\\ \hline
b_k&1.00743371&1.01672795&1.01673709&1.01681829
\end{array}
$$

The [lower bound for minimum modulus 6](../minimum-modulus-6-density-lower-bound/README.md) applies uniformly to every minimum modulus at least $5$. Here we use the class of modulus $k$ to constrain the overlap and the uncovered density among classes with $7$-smooth moduli. We then estimate how much of each remaining class projects onto the region already covered.

**Theorem 2.** Put $\mathcal K=\{5,6,8,9,10,12,14,15,16\}$. Then

$$
\begin{aligned}
\inf_{\substack{k\ge5\\ k\notin\mathcal K}}\rho(k)&\ge1.030933078776>\rho(6),\\
\min_{k\ge5}\rho(k)&=\min_{k\in\mathcal K}\rho(k)>1.00250048.
\end{aligned}
$$

For $k\ge19$ we obtain the uniform lower bound $1.03157758$. For $k=18$ the sharp estimate for the $7$-smooth part alone falls short. We force the classes of moduli $20,24,30,36$ and eliminate the two remaining cases according to the parity of the class of modulus $30$.

**Theorem 3.** For prime minimum moduli we have

$$
\inf_{\substack{p\ge7\\p\ \mathrm{prime}}}\rho(p)>1.04433809,\qquad
\inf_{\substack{p\ge11\\p\ \mathrm{prime}}}\rho(p)>1.06618654.
$$

The class modulo seven constrains the projections onto the seven-smooth coordinates. For $11\le p\le79$ we estimate the class modulo $p$ together with the other classes of modulus $bp$ for seven-smooth $b$. For $p\ge83$ the capacity bound alone suffices. The second bound improves on $1+10^{-33}$ in [Filaseta, Kalogirou and Klein, Theorem 2](https://arxiv.org/abs/2610.34541v2) under the same hypothesis $p\ge11$.

Motivated by the [construction for minimum modulus 6](../minimum-modulus-6-density/README.md), we conjecture that

$$
\rho(6)=\min_{k\ge5}\rho(k).
$$

The [verifier](../../verifier/checks/verify_small_moduli.py) requires Python, NumPy and SciPy. Run these commands from the repository root. The first checks the eight bounds using the stated tail estimate. The second also recomputes the block sums through $10^8$ and the bound on the infinite tail.

~~~sh
python -B verifier/checks/verify_small_moduli.py
python -B verifier/checks/verify_small_moduli.py --full
~~~

The [prime minimum modulus verifier](../../verifier/checks/verify_prime_minima.py) uses the certified tail bounds for the eleven and fourteen resampling plans.

~~~sh
python -B verifier/checks/verify_prime_minima.py
~~~

## Numerical checks for minimum modulus 18

The [verification driver](../../verifier/checks/minimum_modulus_18/verify.py) runs the numerical checks by case. Run it from the repository root with Python assertions enabled.

- **audit** checks the partition modulo six, the threshold inequalities and the program entry points. It skips capacity and projection calculations.
- **end** recomputes the charges for primes from $41$ through $131$ and the last two cases using the stated tail bounds.
- **all** runs the numerical checks for capacities, positions, projections and tails. It stops on the first failure.

The programs check inequalities under specified case assumptions. The mathematical reductions to these assumptions are part of the manuscript.

~~~sh
python -B verifier/checks/minimum_modulus_18/verify.py audit
python -B verifier/checks/minimum_modulus_18/verify.py end
python -B verifier/checks/minimum_modulus_18/verify.py all
~~~

The construction for minimum modulus six and the uniform lower bound have separate checks.

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_all.py
python -B verifier/checks/verify_density_lower_bound.py
~~~

[Results over the integers](../../README.md#results-over-the-integers)
