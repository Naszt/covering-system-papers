# An Integer Covering System with Minimum Modulus 44

English | [简体中文](README_CN.md)

Building on Tyler Owens’s covering of minimum modulus $42$, Bijiachen freed a family of moduli in the seven-branch tree and used them to repair the gap left by the class of modulus $42$. A $41$-branch arrow repairs the gap left by modulus $43$.

[Construction tables in English](construction-tables-en.md) · [Comparison with later public work](../../2026-09-06/README.md#comparison-with-later-public-work)

## Verification scope

- **$40$ (Nielsen).** The 25 fixed-branch blocks passed the global covering and distinctness checks in C++. Their recursive union covers almost everywhere. Completion with the unused prime $107$ gives a finite pointwise cover of the integers.
- **$42$ (fixed-branch variant of Owens's construction).** The 26 blocks passed the same global checks. The unused prime $97$ gives finite completion. In §3.18 of this variant, $89$ fills the last three exits of $67$.
- **$44$ (Bijiachen's original replacement).** The repair positions relative to the original Owens transcription, minimum modulus $44$ and distinctness across all powers passed verification. This replacement uses the single-exit condition in §3.18. On December 5 the replay again verified distinctness for $966\,234$ depth families. The absolute placements for the full tree still need to be resolved. An earlier replay with assigned representatives left nine placements open in Owens §3.7. The current default context diagnostic stops at O32_MAIN and uses different representative assumptions.

The bundled table check compares ordered transcriptions block by block. [Reproduction notes](../../verifier/README.md#minimum-modulus-construction-tables)

## Where to find the result in the September 6, 2026 manuscript

- Attribution to Bijiachen and construction notation. [Pages 15–18](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=15>)
- The specific replacements in Owens’s construction. [Page 19](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=19>)

[Back to results](../../README.md#main-results) · [Archive and verification](../../2026-09-06/README.md)
