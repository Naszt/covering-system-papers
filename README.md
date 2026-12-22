# Covering Systems

English | [简体中文](README_CN.md)

P. Erdős introduced covering systems of the integers in 1950. A covering system consists of finitely many congruence classes $a_i+n_i\mathbb Z$ with pairwise distinct $n_i>1$ whose union is $\mathbb Z$. Over a Dedekind domain, the moduli are nonzero proper ideals. We represent local residue classes at prime ideals by rooted regular trees, giving a common combinatorial framework for these problems.

The papers in this series use the coordinates, depths and arrow notation of the framework paper. Each prime ideal or abstract coordinate labels a tree, and its norm determines the branching degree. For example, a class modulo $3^2$ is a two-digit prefix $3_w$ on the ternary axis, and recursion from that node is written $3_w3^\uparrow(\ldots)$. In other rings, distinct prime ideals of the same norm carry separate labels. [Framework paper](papers/abstract-covering-system-framework/README.md)

# Statement

At least ten of the main results in this repository date from before September 2026. Between completing the research and preparing it for release, we saw new work on some of the same problems. Some conclusions overlap with our earlier results, while others go further.  
Fortunately, we had collected our main constructions, theorems and proofs in a 49-page Chinese manuscript and stored an OpenTimestamps (OTS) receipt for it on September 6, 2026. The timestamp makes the existence of the file at that time independently verifiable. We have felt compelled to make the manuscript public to document that we had obtained these results earlier. [Original Chinese manuscript](<2026-09-06/覆盖系统-26-9-6.pdf>)

The paper pages identify the relevant manuscript pages where applicable and distinguish later results, proofs, improvements and computational checks. [Archive and timestamp verification](2026-09-06/README.md) · [Comparison with later public work](2026-09-06/README.md#comparison-with-later-public-work)

The repository also includes a C++ verifier and scripts for reproducing selected finite covers, recursive constructions and numerical certificates. The documentation lists the inputs and scope of each check. [Verifier documentation](verifier/README.md)

# Main results

## Abstract covering systems framework

**[A Framework for Abstract Covering Systems](papers/abstract-covering-system-framework/README.md)**

Labelled products of trees give a common model for coverings over the integers, Dedekind domains and arbitrary integral branching spectra. A cylinder’s full depth vector determines its modulus, and its prefixes determine the residue class.  
Ordinary completion uses one new tree. Completion on the original fixed finite set of coordinates works when the allowed proper moduli are closed under taking multiples, a finitely nested arrow expansion covers almost everywhere with distinct moduli, and at least one allowed modulus is unused. The finite cover can retain any specified finite collection of old classes.  
The accompanying C++ verifier includes source code and can check coverage by taking unions and differences in prefix trees. [C++ verifier](verifier/README.md)

## Results over the integers

**[An Integer Covering System with Minimum Modulus 48](papers/minimum-modulus-48/README.md)**

We construct a finite covering of the integers by classes with pairwise distinct moduli. The smallest modulus is $48$, attained by $22+48\mathbb Z$.

As early as 2025, building on the work of Nielsen and Owens, we constructed an integer covering system with minimum modulus $44$. Our manuscript archived on September 6, 2026 records this construction.
We subsequently raised the minimum to $48$ by rearranging branches at small primes and filling the remaining gaps with seventy tables at larger primes.

**[The Minimum Gap Between Moduli in Integer Covering Systems](papers/minimum-modulus-gap/README.md)**

Every finite covering of the integers with distinct moduli greater than one contains two moduli differing by at most $36$. A finite covering with minimum gap exactly $6$ exists.

**[An Upper Bound on the Density Sum of Covering Systems with Minimum Modulus 6](papers/minimum-modulus-6-density/README.md)**

The sum of reciprocal moduli $\rho(\mathcal C)=\sum_i 1/m_i$ is the average covering multiplicity over one period. We construct a finite distinct covering system of the integers with minimum modulus exactly $6$ and $\rho(\mathcal C)<1.030933078776$.
The archived manuscript records the value $4979/4800$. After the archive we refined Jiachen Bi’s six-exit construction by redistributing overlap and reusing auxiliary primes at different depths.

**[Upper Bounds on the Density Sum of Covering Systems with Prescribed Minimum Modulus](papers/minimum-modulus-density/README.md)**

For each $5\le k\le48$ we construct finite distinct covering systems with minimum modulus exactly $k$. In particular, $\rho(5)\le2765136169/2483712000$, $\rho(8)\le9/8$ and $\rho(10)\le59/48$.

**[A Lower Bound on the Density Sum of Covering Systems with Minimum Modulus 6](papers/minimum-modulus-6-density-lower-bound/README.md)**

Let $\rho(6)$ be the infimum of the density sums of finite distinct covering systems of the integers with minimum modulus exactly $6$. We prove $\rho(6)>1.00250048$. The same uniform bound holds whenever the minimum modulus is at least $5$.

**[Density Bounds for Covering Systems with Small Minimum Moduli](papers/minimum-modulus-density-lower-bound/README.md)**

Let $\mathcal K=\{5,6,8,9,10,12,14,15,16\}$. We prove that $\rho(k)\ge1.030933078776>\rho(6)$ for every $k\ge5$ outside $\mathcal K$, with a separate argument for $k=18$. Together with the preceding density bound, this gives $\min_{k\ge5}\rho(k)=\min_{k\in\mathcal K}\rho(k)>1.00250048$. We conjecture that the minimum occurs at $k=6$.

We give individual bounds for the other eight candidates, including $\rho(5)>1.01270163$ and $\rho(16)>1.01681829$.

For primes $p\ge7$ we prove $\rho(p)>1.04433809$. For $p\ge11$ we obtain $\rho(p)>1.06618654$, improving on $1+10^{-33}$ in [Filaseta, Kalogirou and Klein, Theorem 2](https://arxiv.org/abs/2610.34541v2) for the same range.

**[A Density Lower Bound for Covering Systems with Minimum Modulus at Least 10,000](papers/minimum-modulus-10000-density-lower-bound/README.md)**

Every finite covering system of the integers with distinct moduli all at least $10000$ has reciprocal sum greater than $2.1096$. More precisely, $\inf_{k\ge10000}\rho(k)>2.10962138$.

**[Indecomposable Multiple Covering Systems with Distinct Moduli](papers/indecomposable-multiple-coverings/README.md)**

A small set of completion classes serves several recursive layers at once. This gives finite double and triple covers of the integers with distinct moduli, each of which cannot be partitioned into two covers.  
The double cover can have a reciprocal-modulus sum arbitrarily close to $2$. The paper compares several explicit constructions. The appendix gives the $25$-class example, where $0,2,5$ give a triangle witnessing indecomposability.

## Results over integral domains

**Polynomial rings**

**[Covering Systems with Large Minimum Degrees over Finite Fields](papers/polynomial-ring-constructions/README.md)**

We construct finite covering systems of $\mathbb F_q[x]$ with pairwise distinct nonconstant monic moduli. For $q=2,3,4,5$, the minimum degrees of the moduli are $8,3,1,1$, respectively. The numbers of moduli attaining these degrees are $103,5,1,3$, respectively.
Allowing arbitrary irreducible factors and their powers, we prove that the minimum modulus degrees of any finite distinct covers over these four fields are at most $19,8,5,3$, respectively.

**[No Distinct Covering Systems over $\mathbb F_q[x]$ for $q\ge9$](papers/polynomial-ring-nonexistence/README.md)**

For prime powers $q\ge9$, there is no finite cover of $\mathbb F_q[x]$ with distinct nonconstant monic moduli.  
The archived manuscript excludes $q\ge13$ using pure-power preprocessing, a local lemma and distortion estimates. The September 7–8 proof for $q=11$ splits the contribution according to total degree in linear factors and bounds the total cost strictly below $0.972$.  
The December 12 proof for $q=9$ uses first-digit overlaps and gives $J\le0.999683492425$ with all powers allowed. Together with the constructions, this leaves $q=7,8$ open in this series.

**[Covering Multiplicity over Polynomial Rings over Finite Fields](papers/polynomial-ring-multiplicity/README.md)**

Let $r_q$ be the largest $r$ for which a finite family of residue classes with distinct monic nonconstant moduli covers every polynomial in $\mathbb F_q[x]$ at least $r$ times.

$$
\begin{array}{c|rrrrrr}
q&2&3&4&5&7&8\\ \hline
\mathrm{Lower}&6&3&2&1&0&0\\
\mathrm{Upper}&11&5&3&2&1&1
\end{array}
$$

For $q=7,8$, the existence of a cover remains open.

**Cyclotomic rings**

**[Classification of Covering Systems in Cyclotomic and Maximal Real Cyclotomic Integer Rings](papers/cyclotomic-coverings/README.md)**

We classify finite coverings by distinct moduli according to the conductor. The ring $\mathbb Z[\zeta_n]$ admits a covering system exactly when $n=2^a$ with $a\ge0$, or $n=3,6$.  
For the ring of integers of the maximal real subfield, the corresponding cases are $n=2^a$ and $n=3\cdot2^a$. Both proofs use prime-ideal norm spectra with multiplicities.  
The archived manuscript contains the full classification for cyclotomic integer rings. Interval estimates accounting for all powers later excluded the two remaining real rings $R_5^+=R_{10}^+$ and $R_9^+=R_{18}^+$.

## Abstract results

**[Symmetry Breaking in Covering Systems](papers/symmetry-breaking/README.md)**

For the labelled branching spectrum $P=(3,5,6,6,21,22)$, splitting the old ternary recursive branch and assigning the two parts to the $21$- and $22$-way coordinates gives a finite cover with all powers allowed.  
On the shifted spectrum, obtained by reducing each branching degree by one and restricting depths to $0$ or $1$, every arrangement leaves at least four cells uncovered, and this bound is attained. This disproves the conjectured implication from squarefree nonexistence on the shifted spectrum to nonexistence on the original one.

Five coordinates suffice. The spectra $(3,4,6,12,12)$ and $(3,4,6,11,14)$ admit finite covers with distinct moduli, while the shifted squarefree boxes miss at least one and two cells respectively, with equality attainable. For $p_j=2^{j-1}+2$ every finite shifted prefix has minimum uncovered count one, yet the first six original coordinates already admit a finite cover.

**[Modulus-Use and Covering Multiplicity in Abstract Covering Systems](papers/modulus-multiplicity-duality/README.md)**

Suppose the labelled branching spectrum satisfies the Mertens-type asymptotic $M_P(x)=\prod_{p_i\le x}(1-1/p_i)^{-1}\sim C(\log x)^\delta$ with $C,\delta>0$.  
When each modulus is used at most $s$ times, the maximum multiplicity guaranteed by a finite cover satisfies $r_P(s)\sim Cs(\log s)^\delta$.  
The lower bound copies covering layers as trees are added, and the upper bound uses distortion to control coordinates with large norms. For the integers, $r_{\mathbb Z}(s)\sim e^\gamma s\log s$.

**[The Asymptotic Covering Threshold for Products of Trees of Equal Branching Degree](papers/equal-branching-threshold/README.md)**

For $m$ labelled $n$-ary trees, a modulus is the full depth vector. The least number of coordinates admitting a finite cover with distinct moduli is $(1+o(1))n\log n$.  
The upper bound uses only the first layer and makes one greedy choice per nonempty support. The lower bound allows all depths and applies the local lemma to events with intersecting supports.
