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

Run from the repository root. The first command checks the bundled exit tables and basic finite covers over the three-, four- and five-element fields. The next three check the degree-seven and degree-eight binary-field covers and the degree-three ternary-field cover. The last replays the rigorous bound for $q=11$. [Fixed interval certificate](examples/q11_certificate.json)

~~~sh
python -B verifier/checks/verify_exit_constructions.py
python -B verifier/checks/verify_f2_degree_seven.py
python -B verifier/checks/verify_f2_degree_eight.py
python -B verifier/checks/verify_f3_degree_three.py
python -B verifier/checks/verify_q11_linear_degree_split.py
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

## Minimum-modulus construction tables

From the repository root, run `python -B verifier/checks/read_construction_tables.py` with a C++23-capable G++. The script compares each ordered tree transcribed from the Markdown tables with the corresponding bundled input. This checks transcription equivalence.
