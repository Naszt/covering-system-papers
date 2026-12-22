# Upper Bounds on the Density Sum of Covering Systems with Prescribed Minimum Modulus

English | [简体中文](README_CN.md)

Chunyin Zhao, Jiachen Bi · [doi:10.5281/zenodo.25503315](https://doi.org/10.5281/zenodo.25503315)

[PDF](minimum-modulus-density.pdf) · [Chinese version, p. 8](minimum-modulus-density.pdf#page=8) · [TeX source](minimum-modulus-density.tex)

Compile the TeX source twice with XeLaTeX in this directory for the bilingual PDF.

Let $\rho(k)$ be the infimum of $\rho(\mathcal C)=\sum_i 1/m_i$ over finite covers of the integers by residue classes with distinct moduli and minimum modulus exactly $k$. For every entry below and every $\varepsilon>0$, we construct such a cover with $\rho(\mathcal C)<C_k+\varepsilon$. Hence $\rho(k)\le C_k$.

$$
\begin{array}{c|r|c|r}
k&C_k&k&C_k\\ \hline
5&\frac{2765136169}{2483712000}&12&\frac{61}{48}\\
8&\frac{9}{8}&14&\frac{4898951708819713}{1960304467968000}\\
9&\frac{551}{432}&15&\frac{231424576509661}{93347831808000}\\
10&\frac{59}{48}&16&\frac{222845902783307}{85880005263360}
\end{array}
$$

For $k=5$ we start at $9/8$, replace a class whose even integers alone need covering by a seven-way branching construction, and reduce the overlap at four exits. For $k=8$, only 39 path families suffice to reach $9/8$ in the limit. The full set of constructions covers $5\le k\le48$. See also the [sharper result for six](../minimum-modulus-6-density/README.md) and [lower bounds for the eight entries above](../minimum-modulus-density-lower-bound/README.md).

For $40\le k\le48$ we have $\rho(k)<U_k$. We use four constructions with minimum moduli $42,44,45,48$. For each remaining entry we add $0+k\mathbb Z$ to the next construction with larger minimum modulus at a cost of $1/k$.

$$
\begin{array}{c|r|c|r|c|r}
k&U_k&k&U_k&k&U_k\\ \hline
40&3.7409229181&43&4.2064854084&46&6.4663564080\\
41&3.7403131620&44&4.1832295945&47&6.4658938733\\
42&3.7159229181&45&5.8778650648&48&6.4446172775
\end{array}
$$

## Verification

Run these commands from the repository root. With MinGW-w64, append -lshell32 to each compiler command and use the .exe suffix for both executables throughout.

~~~sh
g++ -std=c++23 -O2 -pthread verifier/checks/minimum_modulus_density/verify_fixed_cover.cpp -o verify_fixed_cover
g++ -std=c++23 -O2 -pthread verifier/checks/minimum_modulus_density/verify_bi45.cpp -o verify_bi45
python -B verifier/checks/minimum_modulus_density/verify.py ./verify_fixed_cover ./verify_bi45
python -B verifier/lean48/verify.py
~~~

The first Python command in the [verification instructions](../../verifier/checks/minimum_modulus_density/) recomputes all 44 minimum moduli and exact costs. It invokes the two C++ programs to check coverage and distinctness for 38 recursive expressions. The second checker uses compressed exponent sets for the minimum-45 construction. Each row gives $k$, the path family count and $\lfloor 10^{10}C_k\rfloor+1$. Omit both executable arguments for arithmetic checks alone.

The last command replays the [minimum-48 proof](../minimum-modulus-48/README.md) with Lean 4.33.1. The cost calculation uses the same [node table](../../verifier/lean48/tree.dat).
