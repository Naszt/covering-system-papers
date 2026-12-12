# An Integer Covering System with Minimum Modulus 48

English | [简体中文](README_CN.md)

Chunyin Zhao, Jiachen Bi · [doi:10.5281/zenodo.25115245](https://doi.org/10.5281/zenodo.25115245)

[PDF](minimum-modulus-48.pdf) · [Chinese version, p. 35](minimum-modulus-48.pdf#page=35) · [TeX source](minimum-modulus-48.tex)

We construct a finite covering of the integers by classes with pairwise distinct moduli. The smallest modulus is $48$, attained by $22+48\mathbb Z$. Building on Nielsen’s $40$ and Owens’s $42$, we first raise the minimum modulus to $44$, then rearrange branches at small primes and complete the construction with seventy tables at larger primes.

[Lean theorem](../../verifier/lean48/Theorem48.lean) · [Complete node table](../../verifier/lean48/tree.dat) · [Axis orders](../../verifier/lean48/orders.txt)

Run the following command from the repository root with Python 3 and Lean 4.33.1. It unpacks the certificates and compiles the proof in a temporary directory. Lean reconstructs the missed-point formula, checks the LRAT proof and proves pointwise coverage, distinctness and the minimum-modulus witness for the finite system. The computations use `native_decide`.

~~~text
python -B verifier/lean48/verify.py
~~~

Compile `minimum-modulus-48.tex` twice with XeLaTeX in this directory to build the bilingual PDF.

## Earlier constructions and the manuscript

Building on Tyler Owens’s covering of minimum modulus $42$, we freed a family of moduli in the seven-branch tree and used them to repair the gap left by the class of modulus $42$. A $41$-branch arrow repairs the gap left by modulus $43$.

[Comparison with later public work](../../2026-09-06/README.md#comparison-with-later-public-work)

## Verification scope

- **$40$ (Nielsen).** The 25 fixed-branch blocks passed the global covering and distinctness checks in C++. Their recursive union covers almost everywhere. Completion with the unused prime $107$ gives a finite pointwise cover of the integers.
- **$42$ (fixed-branch variant of Owens's construction).** The 26 blocks passed the same global checks. The unused prime $97$ gives finite completion. In §3.18 of this variant, $89$ fills the last three exits of $67$.
- **$44$ (original replacement).** The repair positions relative to the original Owens transcription, minimum modulus $44$ and distinctness across all powers passed verification. This replacement uses the single-exit condition in §3.18. On December 5 the replay again verified distinctness for $966\,234$ depth families. The absolute placements for the full tree still need to be resolved. An earlier replay with assigned representatives left nine placements open in Owens §3.7. The current default context diagnostic stops at O32_MAIN and uses different representative assumptions.
- **$44$ (fixed-branch variant).** Reassigning the inputs at $89$ and $127$ and eight references in the fixed-branch $42$ variant yields $34$ root terms and $579\,866$ depth families. The whole tree passed the coverage and distinctness checks. This variant is the starting point for $48$.

The checker compares the ordered expressions in both versions of Appendix A and matches each block against the original transcription. [Reproduction notes](../../verifier/README.md#minimum-modulus-construction-tables)

## The construction for 44 in the September 6, 2026 manuscript

We completed the construction raising the minimum from $42$ to $44$ as early as 2025.

- [Pages 15–18](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=15>) introduce the notation. Page 15 credits Jiachen Bi for the construction.
- [Page 19](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=19>) gives the specific replacements in Owens’s construction that raise the minimum from $42$ to $44$.

[Back to results](../../README.md#main-results) · [Archive and verification](../../2026-09-06/README.md)
