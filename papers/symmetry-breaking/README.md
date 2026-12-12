# Symmetry Breaking in Covering Systems

English | [简体中文](README_CN.md)

Chunyin Zhao · Jiachen Bi · [DOI 10.5281/zenodo.25114118](https://doi.org/10.5281/zenodo.25114118)

Recording the first exit from each recursive path gives a squarefree box with each branching degree reduced by one. Its minimum uncovered fraction equals the minimum uncovered measure under ordered recursion on the original spectrum.

For the labelled branching spectrum $P=(3,5,6,6,21,22)$, split the old ternary recursive branch and assign the two pieces to the $21$- and $22$-branch coordinates. This gives a finite cover when all powers are allowed. Decrease each branching degree by one and restrict every depth to $0$ or $1$, and every arrangement leaves at least four cells uncovered. Four is attainable. This disproves the conjectured implication from squarefree nonexistence on the shifted spectrum to nonexistence on the original one.

Five coordinates suffice. The spectra $(3,4,6,12,12)$ and $(3,4,6,11,14)$ admit finite covers with distinct moduli, while the shifted squarefree boxes miss at least one and two cells respectively, with equality attainable. For $p_j=2^{j-1}+2$ every finite shifted prefix has minimum uncovered count one, yet the first six original coordinates already admit a finite cover.

The English text comes first. The full Chinese text starts on page 14.

[Bilingual PDF](symmetry-breaking.pdf) · [XeLaTeX source](symmetry-breaking.tex) · [Vector figures](figures/)

Run the following command twice in this directory.

~~~sh
xelatex symmetry-breaking.tex
~~~

[Replay the squarefree calculation](../../verifier/README.md#symmetry-breaking)

## Where to find the result in the September 6, 2026 manuscript

- The conjecture and the gap on the first four coordinates. [Pages 24–25](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=24>)
- The six-coordinate counterexample. The matching four-cell construction was written up later. [Page 26](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=26>)

[Back to results](../../README.md#main-results) · [Archive and verification](../../2026-09-06/README.md)
