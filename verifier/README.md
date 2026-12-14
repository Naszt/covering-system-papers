# C++ covering verifier

English | [简体中文](README_CN.md)

Build the verifier from this directory with a GNU C++ compiler using libstdc++.

~~~sh
g++ -std=c++23 -O1 src/covering.cpp -o covering
~~~

For MinGW-w64 on Windows, run the following command in its toolchain environment.

~~~powershell
g++ -std=c++23 -O1 src/covering.cpp -o covering.exe -lshell32
~~~

| Command | Input and expected result |
| --- | --- |
| `./covering --classic` | Replays the union and subtraction for the two blocks in §4.2 of the framework paper. |
| `./covering --box-file examples/finite_classic.box` | Checks the five explicit classes and reports `12/12`, exact measure `1/1`, and the certificate replay. |
| `./covering --baseline` | Checks the twelve depth-vector families of the five- and seven-way arrows and reports `48/48` finite exit types. Theorem 1 gives finite completion. |

In Windows PowerShell use `.\covering.exe` in place of `./covering`.

## Polynomial rings

Run from the repository root. The first command checks the bundled exit tables and basic finite covers over the three-, four- and five-element fields. The next three check the degree-seven and degree-eight binary-field covers and the degree-three ternary-field cover. The last three verify the bounds for $q\ge13$, $q=11$ and $q=9$, respectively. The full $q=9$ check requires GNU C++17 with signed 128-bit integers. [Fixed interval certificate](examples/q11_certificate.json)

~~~sh
python -B verifier/checks/verify_exit_constructions.py
python -B verifier/checks/verify_f2_degree_seven.py
python -B verifier/checks/verify_f2_degree_eight.py
python -B verifier/checks/verify_f3_degree_three.py
python -B verifier/checks/verify_polynomial_large.py
python -B verifier/checks/verify_q11_linear_degree_split.py
python -B verifier/checks/f9_root_overlap.py --full
~~~

For *Covering Systems with Large Minimum Degrees over Finite Fields*, the next checks reproduce the $103$ degree-eight moduli (§5.4), the five cubic moduli (§7.3) and all five upper bound calculations (§8), respectively. Keep Python assertions enabled. [Binary Lean proof](leanF2/README.md)

~~~sh
python -B verifier/checks/verify_four_degree_constructions.py
python -B verifier/checks/f3_five_joint.py
python -B verifier/checks/verify_degree_credits.py
~~~

### Covering multiplicity over polynomial rings

[Appendix A](../papers/polynomial-ring-multiplicity/polynomial-ring-multiplicity.pdf#page=10) describes the finite expansion and the numerical bounds. Run these commands from the repository root to check the finite constructions, the expectation bounds and the exclusion of three-fold covers for $q=5$, respectively. Use Python 3.10 or later. The third command also requires g++ with C++17 and signed 128-bit integer support.

~~~sh
python -B verifier/checks/polynomial_multiplicity/fq_multicover.py
python -B verifier/checks/polynomial_multiplicity/verify_pointwise_multiplicity.py
python -B verifier/checks/polynomial_multiplicity/verify_f5_three_exclusion.py
~~~

## Cyclotomic integer rings

Run from the repository root. The first command checks the positive constructions. The remaining commands check the exclusion bounds for cyclotomic rings and maximal real subfields, including the two small real cases separately. The third command requires G++ with C++17. The last requires NumPy, Numba and mpmath.

~~~sh
python -B verifier/checks/verify_exit_constructions.py --cyclotomic
python -B verifier/checks/cyclotomic/verify_general_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_all_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_real_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_small_real.py
~~~

## Symmetry breaking

From the repository root, run `python -B verifier/checks/verify_exit_constructions.py`. The output `Squarefree side 20 21 uncovered: 4` checks that the explicit arrangement attains four uncovered cells.

## Density sum for minimum modulus 6

Run from the repository root with Python 3.10 or later and assertions enabled. The [combined checker](checks/minimum_modulus_6/verify_all.py) uses only the standard library and checks branch tables, exponent restrictions and replacement costs with exact arithmetic. Lemma 1 proves pointwise coverage without enumerating all completed classes.

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_all.py
~~~

Check the last two alternatives of Appendix A.5 separately.

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_density_six_partial.py
python -B verifier/checks/minimum_modulus_6/verify_density_six_concentrated.py
~~~

## Lower bound for the density sum at minimum modulus 6

Run the following command from the repository root with Python assertions enabled. The [verifier](checks/verify_density_lower_bound.py) uses integer and rational arithmetic from the standard library to check the resampling parameters, grid sums and infinite tail bound in [Appendix A](../papers/minimum-modulus-6-density-lower-bound/minimum-modulus-6-density-lower-bound.pdf#page=8). The last line reports `gap`, approximately $0.00250048225544$, the excess over $1$ in the lower bound of Theorem 1.

~~~sh
python -B verifier/checks/verify_density_lower_bound.py
~~~

## Minimum-modulus construction tables

This check reads Appendix A in both languages from `papers/minimum-modulus-48/minimum-modulus-48.tex`. From the repository root, run `python -B verifier/checks/read_construction_tables.py` with a C++23-capable G++. The script compares each ordered tree transcribed from the TeX tables with the corresponding bundled input. This checks transcription equivalence.

## Lean proof for minimum modulus 48

Run this command from the repository root. See [An Integer Covering System with Minimum Modulus 48](../papers/minimum-modulus-48/README.md) for the inputs, toolchain and theorem.

~~~text
python -B verifier/lean48/verify.py
~~~
