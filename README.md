# Covering Systems

English | [简体中文](README_CN.md)

P. Erdős introduced covering systems of the integers in 1950. A covering system consists of finitely many congruence classes $a_i+n_i\mathbb Z$ with pairwise distinct $n_i>1$ whose union is $\mathbb Z$. Over a Dedekind domain, the moduli are nonzero proper ideals. We represent local residue classes at prime ideals by rooted regular trees, giving a common combinatorial framework for these problems.

The papers in this series use the coordinates, depths and arrow notation of the framework paper. Each prime ideal or abstract coordinate labels a tree, and its norm determines the branching degree. For example, a class modulo $3^2$ is a two-digit prefix $3_w$ on the ternary axis, and recursion from that node is written $3_w3^\uparrow(\ldots)$. In other rings, distinct prime ideals of the same norm carry separate labels. [Framework paper](papers/abstract-covering-system-framework/README.md)

# Statement

At least ten of the main results in this repository date from before September 2026. Between completing the research and preparing it for release, we saw new work on some of the same problems. Some conclusions overlap with our earlier results, while others go further.  
Fortunately, we had collected our main constructions, theorems and proofs in a 49-page Chinese manuscript and stored an OpenTimestamps (OTS) receipt for it on September 6, 2026. The timestamp makes the existence of the file at that time independently verifiable. We have felt compelled to make the manuscript public to document that we had obtained these results earlier. [Original Chinese manuscript](<2026-09-06/覆盖系统-26-9-6.pdf>)

Each paper page points to the relevant pages of the original and identifies proofs, improvements and computational checks added after the timestamp. [Archive and timestamp verification](2026-09-06/README.md) · [Comparison with later public work](2026-09-06/README.md#comparison-with-later-public-work)

The repository also includes a C++ verifier and scripts for reproducing selected finite covers, recursive constructions and numerical certificates. The documentation lists the inputs and scope of each check. [Verifier documentation](verifier/README.md)

# Main results

## Abstract covering systems framework

**[A Framework for Abstract Covering Systems](papers/abstract-covering-system-framework/README.md)**

Labelled products of trees give a common model for coverings over the integers, Dedekind domains and arbitrary integral branching spectra. A cylinder’s full depth vector determines its modulus, and its prefixes determine the residue class.  
Ordinary completion uses one new tree. Completion on the original fixed finite set of coordinates works when the allowed proper moduli are closed under taking multiples, a finitely nested arrow expansion covers almost everywhere with distinct moduli, and at least one allowed modulus is unused. The finite cover can retain any specified finite collection of old classes.  
The accompanying C++ verifier includes source code and can check coverage by taking unions and differences in prefix trees. [C++ verifier](verifier/README.md)

## Results over the integers

**[An Integer Covering System with Minimum Modulus 44](papers/minimum-modulus-44/README.md)**

Jiachen Bi modifies Tyler Owens’s construction of minimum modulus $42$.  
The construction frees a family of moduli in the seven-way tree to fill the gap left by the class of modulus $42$, then uses a $41$-way arrow to repair the gap left by the class of modulus $43$.  
The constructions for $40$ and the fixed-branch variant for $42$ passed global coverage and modulus-distinctness checks and can be rigorously completed to finite covers. For $44$, the relative replacement, minimum modulus and modulus distinctness passed verification.

**[An Upper Bound on the Density Sum of Covering Systems with Minimum Modulus 6](papers/minimum-modulus-6-density/README.md)**

The sum of reciprocal moduli $\rho=\sum_j 1/m_j$ gives the average covering multiplicity over a common period. For minimum modulus $6$, the archived manuscript records the value $4979/4800$.  
After the timestamp, several coordinated replacements in the six-exit construction improved the bound. The calculation includes the full power tails and allows an arbitrarily small cost for finite completion, giving $\sigma(6)<1.0335$.

**[Indecomposable Multiple Covering Systems with Distinct Moduli](papers/indecomposable-multiple-coverings/README.md)**

A small set of completion classes serves several recursive layers at once. This gives finite double and triple covers of the integers with distinct moduli, each of which cannot be partitioned into two covers.  
The double cover can have a reciprocal-modulus sum arbitrarily close to $2$. The paper compares several explicit constructions. The appendix gives the $25$-class example, where $0,2,5$ give a triangle witnessing indecomposability.

## Results over integral domains

**Polynomial rings**

**[Explicit Covering Systems for Univariate Polynomial Rings over Finite Fields](papers/polynomial-ring-constructions/README.md)**

We construct finite covers of $\mathbb F_q[x]$ for $q=2,3,4,5$ with pairwise distinct nonconstant monic moduli.  
The archived manuscript includes a construction over $\mathbb F_2[x]$ with minimum modulus degree at least $7$. Later work rearranges the outer inputs and the final binary block to reach minimum degree $8$. Over $\mathbb F_3[x]$, irreducible factors of degree at most three suffice to attain minimum modulus degree $3$. The covers over the four- and five-element fields use one and three linear moduli, respectively.

**[Nonexistence of Covering Systems for Univariate Polynomial Rings over Finite Fields](papers/polynomial-ring-nonexistence/README.md)**

For prime powers $q\ge11$, there is no finite cover of $\mathbb F_q[x]$ with distinct nonconstant monic moduli.  
The archived manuscript excludes $q\ge13$ using pure-power preprocessing, a local lemma and distortion estimates. The September 7–8 proof for $q=11$ splits the contribution according to total degree in linear factors and bounds the total cost strictly below $0.972$.  
Together with the constructions, this leaves $q=7,8,9$ open in this series.

**Cyclotomic rings**

**[Classification of Covering Systems in Cyclotomic and Maximal Real Cyclotomic Integer Rings](papers/cyclotomic-coverings/README.md)**

We classify finite coverings by distinct moduli according to the conductor. The ring $\mathbb Z[\zeta_n]$ admits a covering system exactly when $n=2^a$ with $a\ge0$, or $n=3,6$.  
For the ring of integers of the maximal real subfield, the corresponding cases are $n=2^a$ and $n=3\cdot2^a$. Both proofs use prime-ideal norm spectra with multiplicities.  
The archived manuscript contains the full classification for cyclotomic integer rings. Interval estimates accounting for all powers later excluded the two remaining real rings $R_5^+=R_{10}^+$ and $R_9^+=R_{18}^+$.

## Abstract results

**[Symmetry Breaking in Covering Systems](papers/symmetry-breaking/README.md)**

For the labelled branching spectrum $P=(3,5,6,6,21,22)$, splitting the old ternary recursive branch and assigning the two parts to the $21$- and $22$-way coordinates gives a finite cover with all powers allowed.  
On the shifted spectrum, obtained by reducing each branching degree by one and restricting depths to $0$ or $1$, every arrangement leaves at least four cells uncovered, and this bound is attained. This disproves the conjectured implication from squarefree nonexistence on the shifted spectrum to nonexistence on the original one.

**[Modulus-Use and Covering Multiplicity in Abstract Covering Systems](papers/modulus-multiplicity-duality/README.md)**

Suppose the labelled branching spectrum satisfies the Mertens-type asymptotic $M_P(x)=\prod_{p_i\le x}(1-1/p_i)^{-1}\sim C(\log x)^\delta$ with $C,\delta>0$.  
When each modulus is used at most $s$ times, the maximum multiplicity guaranteed by a finite cover satisfies $r_P(s)\sim Cs(\log s)^\delta$.  
The lower bound copies covering layers as trees are added, and the upper bound uses distortion to control coordinates with large norms. For the integers, $r_{\mathbb Z}(s)\sim e^\gamma s\log s$.

**[The Asymptotic Covering Threshold for Products of Trees of Equal Branching Degree](papers/equal-branching-threshold/README.md)**

For $m$ labelled $n$-ary trees, a modulus is the full depth vector. The least number of coordinates admitting a finite cover with distinct moduli is $(1+o(1))n\log n$.  
The upper bound uses only the first layer and makes one greedy choice per nonempty support. The lower bound allows all depths and applies the local lemma to events with intersecting supports.
