# Appendix: The Original 38-Class Double Cover

[简体中文](example-38.md) · [Paper overview](README.md)

We construct three disjoint groups of residue classes with 38 distinct moduli. The first and second groups leave disjoint gaps, both covered by the third group. Every integer therefore belongs to at least two classes.

## The first two groups and their gaps

Group 1 consists of
$$
0+2\mathbb Z,\quad 3+2^2\mathbb Z,\quad 1+2^3\mathbb Z,\quad 13+2^4\mathbb Z.
$$
These classes are obtained by repeatedly splitting the remaining binary branch. The sole gap is $5+2^4\mathbb Z$. To form Group 2, take all entries in the first and third columns of the following table. The last column lists the gaps. Each step refines the remaining ternary branch and then splits one branch in base two.

| Entire branch taken | Branch refined in base two | Classes taken in the refinement | Remaining class |
|---|---|---|---|
| $2+3\mathbb Z$ | $0+3\mathbb Z$ | $3+2\cdot 3\mathbb Z,6+2^2\cdot 3\mathbb Z,12+2^3\cdot 3\mathbb Z,24+2^4\cdot 3\mathbb Z$ | $0+2^4\cdot 3\mathbb Z$ |
| $7+3^2\mathbb Z$ | $1+3^2\mathbb Z$ | $1+2\cdot 3^2\mathbb Z,10+2^2\cdot 3^2\mathbb Z,28+2^3\cdot 3^2\mathbb Z$ | $64+2^3\cdot 3^2\mathbb Z$ |
| $22+3^3\mathbb Z$ | $4+3^3\mathbb Z$ | $31+2\cdot 3^3\mathbb Z,58+2^2\cdot 3^3\mathbb Z$ | $4+2^2\cdot 3^3\mathbb Z$ |
| $67+3^4\mathbb Z$ | $13+3^4\mathbb Z$ | $13+2\cdot 3^4\mathbb Z$ | $94+2\cdot 3^4\mathbb Z$ |
| — | $40+3^4\mathbb Z$ | $121+2^2\cdot 3^4\mathbb Z$ | $40+2\cdot 3^4\mathbb Z,283+2^2\cdot 3^4\mathbb Z$ |

## The five-way patches

Each row splits one gap by its residue modulo five. If a gap is $h+n\mathbb Z$, the entry in column $j$ is a class $a+5d\mathbb Z$ with $d\mid n$, $5\nmid d$, $a\equiv h\pmod d$ and $a\equiv j\pmod5$. Thus the entry covers the part of the gap in column $j$. Take each entry only once. The five columns contribute $1,3,4,5,6$ distinct moduli. The groups have $4,15,19$ classes, respectively, and their moduli are distinguished by the largest prime factor $2,3,5$.

| Class to cover | $x\equiv0\bmod 5$ | $x\equiv1\bmod 5$ | $x\equiv2\bmod 5$ | $x\equiv3\bmod 5$ | $x\equiv4\bmod 5$ |
|---|---|---|---|---|---|
| $5+2^4\mathbb Z$ | $0+5\mathbb Z$ | $1+2\cdot 5\mathbb Z$ | $17+2^2\cdot 5\mathbb Z$ | $13+2^3\cdot 5\mathbb Z$ | $69+2^4\cdot 5\mathbb Z$ |
| $0+2^4\cdot 3\mathbb Z$ | $0+5\mathbb Z$ | $6+2\cdot 3\cdot 5\mathbb Z$ | $12+2^2\cdot 3\cdot 5\mathbb Z$ | $48+2^3\cdot 3\cdot 5\mathbb Z$ | $144+2^4\cdot 3\cdot 5\mathbb Z$ |
| $64+2^3\cdot 3^2\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $82+2\cdot 3^2\cdot 5\mathbb Z$ | $28+2^2\cdot 3^2\cdot 5\mathbb Z$ | $64+2^3\cdot 3^2\cdot 5\mathbb Z$ |
| $4+2^2\cdot 3^3\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $58+2\cdot 3^3\cdot 5\mathbb Z$ | $4+2^2\cdot 3^3\cdot 5\mathbb Z$ |
| $94+2\cdot 3^4\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $13+3^3\cdot 5\mathbb Z$ | $94+2\cdot 3^4\cdot 5\mathbb Z$ |
| $40+2\cdot 3^4\mathbb Z$ or $283+2^2\cdot 3^4\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $13+3^3\cdot 5\mathbb Z$ | $364+3^4\cdot 5\mathbb Z$ |

## Indecomposability and periodic verification

A partition into two covers would give a two-colouring in which each pair below had opposite colours. The three pairs form a triangle.

| Integer | Exactly two incident classes |
|---|---|
| $0$ | $0+2\mathbb Z$, $0+5\mathbb Z$ |
| $2$ | $0+2\mathbb Z$, $2+3\mathbb Z$ |
| $5$ | $2+3\mathbb Z$, $0+5\mathbb Z$ |

Over one period of length $6480$, the coverage counts are as follows.

| $r$ | $2$ | $3$ | $4$ |
|---|---:|---:|---:|
| Number of points with $w(x)=r$ in one period | $3759$ | $2506$ | $215$ |

Each of the 38 classes contains at least one point covered exactly twice. Removing any class therefore destroys double coverage. More generally, a finite family with distinct moduli greater than one cannot have constant covering multiplicity. If $M$ is its largest modulus and $L$ a common period, take the Fourier coefficient of the multiplicity function at a primitive $M$-th root of unity. Only the modulus $M$ class contributes, giving $(L/M)\zeta^a\ne0$, whereas a constant multiplicity has zero coefficient there.

From this directory, run `python verify.py` to check the class tables, gap containment, witness triangle and periodic counts. The script parses the numerical tables in the Chinese edition.

[Archived construction, pages 29–30](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=29>) · [Porubský on multiple congruence covers](https://doi.org/10.4064/aa-29-2-159-169) · [Pan and Zhao on irreducible covers](https://doi.org/10.1016/j.aam.2008.09.004)
