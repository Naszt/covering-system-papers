# Appendix: Ordered Recipes for Minimum Moduli 40, 42 and 44

[简体中文](construction-tables.md) · [Paper overview](README.md)

These tables reproduce the formulas for Nielsen's $40$ construction, Owens's $42$ construction and Bijiachen's $44$ replacement. Each numbered table preserves the corresponding section number of the source. The symbols $F^{N_j}$ and $F^{O_j}$ give the output of a section. The final $E_{40},E_{42},E_{44}$ combine the appropriate branches at the root.

Read a subscript on a prime as a local word. Concatenation on one axis appends words, and concatenation on different axes takes their intersection. An ordinary fork sends an input to its specified exit. An arrow repeats its last digit and then takes the specified exit. A bare binary arrow takes the single nonrecursive exit. The symbol $1$ outputs the current cylinder and $0$ gives an empty output. An annotation $x$ refers to coverage by an earlier branch. Check its position at the prefix of the current invocation. In a table, the notation $c$ copies consecutive inputs into ordered groups. Number exits from zero and table entries from one. See the framework for the prefix and copying conventions. [Framework](../abstract-covering-system-framework/README.md)

| Notation | Expansion |
| --- | --- |
| $p_w$, $AB$, $A+B$ | Use the prefix $w$ on axis $p$. Concatenate on one axis and intersect across axes. A sum outputs both sets of leaves from the current position. |
| $p(A_0,\ldots,A_{p-1})$, $p^\uparrow(A_0,\ldots,A_{p-2})$ | The ordinary fork puts $A_j$ at exit $j$. An arrow puts it at every address $(p-1)^k j$ with $k\ge0$. A lone $p^e$ selects a word of length $e$ in context. An arrow on $p^e$ starts after a prefix of length $e-1$. |
| $a_{s:t}$, $[A,B,\ldots]$, $T^{[n]}$ | Insert entries $a_s$ through $a_t$ inclusive, make an ordered list, or insert $n$ copies of $T$, respectively. |
| $(Q c_m)[V]$ | Read $V$ as $m$ consecutive groups and place each in a copy of $Q$. The subscript $+r$ prepends $r$ annotations $x$. A set subscript specifies the zero-based exits to fill. Other finite exits take $x$. The complement sign selects all exits except those listed. Without a subscript, begin at exit zero. |
| $(T(\Box))\star V$, $\Sigma(V)$ | Substitute each member of $V$ into the hole in $T$ to form a new ordered list. The second operation takes the sum of the list from one common prefix. |
| $x$, $x\langle T\rangle$, $x^{=}\langle T\rangle$ | Refer to earlier coverage without adding leaves. The annotation $T$ specifies the shape that must already be covered at the current prefix. The equality mark additionally fixes the placement. The operation $\operatorname{loc}(F,H)$ fills missing annotations in $F$ with $H$. |
| $D_h(F),S_h(F)$ | $D_h$ marks the last shallow binary contribution as already covered and preserves the binary arrow at depth at least $h$. $S_h$ replaces that last contribution by its doubled modulus and shifts the binary arrow one level. Preserve the existing annotations in both operations. |

The tables below retain the same mathematical data. The Chinese edition gives the branch-by-branch commentary, the discussion of alternate readings of the sources and the details of each transcription choice. [Annotated edition](construction-tables.md)



<a id="notation"></a>

$$
(43^\uparrow c_{20})_{+40}[a_{1:40}]
=\bigl(43^\uparrow(x^{[40]},a_1,a_2),\ldots,
       43^\uparrow(x^{[40]},a_{39},a_{40})\bigr).
$$

<a id="m40"></a>

## Nielsen’s construction of minimum modulus 40

<a id="n1"></a>

### §4.1

$$
\begin{aligned}
F &=2_{11111}2^\uparrow
\end{aligned}
$$

<a id="n2"></a>

### §4.2

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=3_{1}\cdot 2_{011}2^\uparrow +3_{21}\cdot 2_{01}2^\uparrow +3_{22}3^\uparrow (2_{0},2_{0}2^\uparrow ),\qquad F_{\mathrm{EXTRA}}=3_{202}3^\uparrow (1,0)
\end{aligned}
$$

<a id="n3"></a>

### §4.3

$$
\begin{aligned}
F &=5(2_{110},2_{110}2^\uparrow ,3(2_{11},3^\uparrow (2_{11},0),3^\uparrow (1,2_{1})),3^\uparrow (2_{110},2_{110}2^\uparrow ),\\
 &\quad 5^\uparrow (2_{1},2_{1}2^\uparrow ,3^\uparrow (1,2_{1}),3^\uparrow (2_{11},2_{11}2^\uparrow )))+5_{44}5^\uparrow (0,0,0,1)
\end{aligned}
$$

<a id="n4"></a>

### §4.4

$$
\begin{aligned}
F_{\mathrm{INITIAL}} &=7(0,2_{10}2^\uparrow ,3(2_{1},2_{10},3^\uparrow (1,2_{1})),5(5^\uparrow (1,2_{1},2_{10},2_{10}2^\uparrow ),2_{1},3(1,2_{1},x),2_{10},\\
 &\quad 5(x,x,x,3^\uparrow (1,2_{1}),x)),3(2_{10}2^\uparrow ,3^\uparrow (2_{10},2_{10}2^\uparrow ),0)\\
 &\quad +5(3_{2}\cdot 2_{10},3_{2}3^\uparrow (1,2_{1}),x,3_{2}3^\uparrow (2_{10},2_{10}2^\uparrow ),5(x,x,x,5^\uparrow (3_{2},3_{2}\cdot 2_{1},3_{2}\cdot 2_{10},3_{2}\cdot 2_{10}2^\uparrow ),x)),\\
 &\quad 5(2_{10}2^\uparrow ,0,3(2_{10}2^\uparrow ,0,x),0,5(x,x,x,3^\uparrow (2_{10},2_{10}2^\uparrow ),x)),0)\\
A &=[2_{1},2_{10},3^\uparrow (1,2_{1}),1,2_{10}2^\uparrow ,3^\uparrow (2_{10},2_{10}2^\uparrow )],\qquad F_{49}=7_{6}7^\uparrow (A)+7_{5}7^\uparrow ((5_{3}\cdot \Box)\star A)+7_{0}7^\uparrow ((5_{43}\cdot \Box)\star A)
\end{aligned}
$$

<a id="n5"></a>

### §4.5

$$
\begin{aligned}
a_{\mathrm{X9}} &=3(0,0,3(1,0,0)),\qquad a_{\mathrm{X1}}=1\\
a_{\mathrm{X4}} &=4,\qquad a_{1:6}=[4,8^\uparrow ,3\cdot 2+27\cdot 1+27^\uparrow \cdot 2,3\cdot 4+27\cdot 4+27^\uparrow \cdot 8^\uparrow ,3\cdot 8^\uparrow +9\cdot 8^\uparrow ,5^\uparrow (1,2,3\cdot 1,4)]\\
a_{7:9} &=[5^\uparrow (8^\uparrow ,3\cdot 2+9\cdot 2,3\cdot 4,3\cdot 8^\uparrow +9\cdot 8^\uparrow ),3\cdot 3(1,2,4)+81^\uparrow (1,4)+5^\uparrow (27^\uparrow \cdot 1,27^\uparrow \cdot 2,27^\uparrow \cdot 4,27^\uparrow \cdot 8^\uparrow ),\\
 &\quad 7^\uparrow (1,2,3\cdot 1,5^\uparrow (1,2,x\langle a_{\mathrm{X9}}\rangle ,4),4,8^\uparrow )]\\
a_{10,4} &=5^\uparrow (3\cdot 3(x\langle a_{\mathrm{X1}}\rangle ,x\langle a_{\mathrm{X4}}\rangle ,1)+9\cdot 2,8^\uparrow ,x\langle a_{\mathrm{X9}}\rangle ,3\cdot 1+9\cdot 4)\\
a_{10,6} &=5^\uparrow (3\cdot 3(x\langle a_{\mathrm{X1}}\rangle ,x\langle a_{\mathrm{X4}}\rangle ,8^\uparrow ),3\cdot 2,3\cdot 4,3\cdot 8^\uparrow )+9\cdot 8^\uparrow\\
a_{10} &=5^\uparrow (3(3(1,4,0),0,0),0,0,0)+7^\uparrow (3\cdot 2+27\cdot 1+27^\uparrow \cdot 2,3\cdot 4+27\cdot 4+27^\uparrow \cdot 8^\uparrow ,3\cdot 8^\uparrow ,a_{10,4},\\
 &\quad 3\cdot 3(1,2,4)+81^\uparrow (1,4)+5^\uparrow (27^\uparrow \cdot 1,27^\uparrow \cdot 2,27^\uparrow \cdot 4,27^\uparrow \cdot 8^\uparrow ),a_{10,6})
\end{aligned}
$$

$$
\begin{aligned}
F &=11^\uparrow (a_{1:10})
\end{aligned}
$$

<a id="n6"></a>

### §4.6

$$
\begin{aligned}
a_{11:12} &=[D_2(F^{N_{5}}),S_2(D_2(F^{N_{5}}))],\qquad F=13^\uparrow (a^{N_{5}}_{1:10},a_{11},a_{12})
\end{aligned}
$$

<a id="n7"></a>

### §4.7

$$
\begin{aligned}
a_{1:6} &=[1,2,4,8,16+32,3(4,2,1)]\\
a_{7:10} &=[3(8,3^\uparrow (8,4),3^\uparrow (2,1)),3^\uparrow (16,32^\uparrow )+64^\uparrow ,5(1,2,9^\uparrow \cdot 1,4,x),\\
 &\quad 5(8,16+32,9^\uparrow \cdot 2,3^\uparrow (16,32^\uparrow )+64^\uparrow ,x)]\\
a_{11} &=5(5^\uparrow (1,2,4,8),3(1,2,4),9^\uparrow \cdot 4,3^\uparrow (8,0)+5^\uparrow (3^\uparrow \cdot 1,3^\uparrow \cdot 2,3^\uparrow \cdot 4,3^\uparrow \cdot 8),x)\\
a_{12:14} &=[11^\uparrow (a_{1:10}),13^\uparrow (a_{1:12}),7(1,2,3\cdot 1,5\cdot 1+25^\uparrow (x,x,1,2),4,8,7^\uparrow (x,1,x,x,2,4))]\\
a_{15} &=7(16+32,3^\uparrow (16,32^\uparrow )+64^\uparrow ,3\cdot 2,5\cdot 2+25^\uparrow (x,x,4,8),3^\uparrow (4,8),a_{12},\\
 &\quad 7^\uparrow (x,8,x,x,16+32,3^\uparrow (16,32^\uparrow )+64^\uparrow ))
\end{aligned}
$$

$$
\begin{aligned}
a_{16} &=5(5^\uparrow (0,0,16+32,3^\uparrow (16,32^\uparrow )+64^\uparrow ),0,0,0,x)\\
 &\quad +7(a_{13},5(0,4,9^\uparrow \cdot 1,8,x),9^\uparrow (1,2),5\cdot 3(1,2,4)+25^\uparrow (x,x),\\
 &\quad 5(5^\uparrow (16+32,3^\uparrow (16,32^\uparrow )+64^\uparrow ,x,x),16+32,9^\uparrow \cdot 2,3^\uparrow (16,32^\uparrow )+64^\uparrow ,x),\\
 &\quad 5(5^\uparrow (3^\uparrow (1,2),3^\uparrow (4,8),x,x),3^\uparrow (8,0),9^\uparrow \cdot 4,0,x)\\
 &\quad +7^\uparrow (5(x,3^\uparrow (x,1),x,1,x),5(x,3^\uparrow (x,2),x,2,x),5(x,3^\uparrow (x,4),x,4,x),5(x,3^\uparrow (x,8),x,8,x),\\
 &\quad 5(x,16+32,x,3^\uparrow (16,32^\uparrow )+64^\uparrow ,x),3^\uparrow (1,2)),7^\uparrow (x,3^\uparrow (4,8),x,x,a_{12},a_{13}))\\
F &=17^\uparrow (x,x,a_{3:16})+289^\uparrow (a_{1},a_{2})
\end{aligned}
$$

<a id="n8"></a>

### §4.8

$$
\begin{aligned}
a_{1:9} &=[4,8^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8^\uparrow ,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),5^\uparrow (1,2,4,8^\uparrow )]\\
a_{10} &=5^\uparrow (3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8^\uparrow ),\qquad a_{\mathrm{X1}}=1\\
a_{\mathrm{X2}} &=2,\qquad a_{11:12}=(7^\uparrow c_{2})[a_{1:10},1,2]\\
a_{13} &=11^\uparrow (x,x,1,2,3\cdot 1,5^\uparrow (x,x,1,x),5^\uparrow (x,2,3\cdot 1,3\cdot 2),3\cdot 2,7^\uparrow (x,x,1,2,x,x),9^\uparrow (1,2))\\
a_{14} &=11^\uparrow (x,x,4,8^\uparrow ,3\cdot 4,5^\uparrow (x,x,4,x),5^\uparrow (x,8^\uparrow ,3\cdot 4,3\cdot 8^\uparrow ),3\cdot 8^\uparrow ,7^\uparrow (x,x,4,8^\uparrow ,x,x),9^\uparrow (4,8^\uparrow ))\\
a_{15:16} &=[13^\uparrow (1,2,a_{1:8},a_{11},a_{12}),17^\uparrow (1,2,a_{1:14})]\\
a_{17,\alpha} &=5^\uparrow (0,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),0),\qquad a_{17,\mathrm{B5},\mathrm{NEW}}=5^\uparrow (9^\uparrow (1,2),0,0,9^\uparrow (4,8^\uparrow ))
\end{aligned}
$$

$$
\begin{aligned}
a_{17,\mathrm{B5}} &=5^\uparrow (9^\uparrow (1,2),x\langle a_{7}\rangle ,x\langle a_{8}\rangle ,9^\uparrow (4,8^\uparrow )),\qquad a_{17,\beta}=7^\uparrow (0,0,0,a_{17,\mathrm{B5}},0,0)\\
a_{17,\mathrm{C}} &=11^\uparrow (x\langle a_{1}\rangle ,x\langle a_{2}\rangle ,5^\uparrow (9^\uparrow (1,2),x\langle a_{7}\rangle ,x\langle a_{8}\rangle ,9^\uparrow (4,8^\uparrow )),\\
 &\quad 7^\uparrow (3\cdot 1,3\cdot 2,3\cdot 4,x\langle a_{17,\mathrm{B5},\mathrm{NEW}}\rangle ,3\cdot 8^\uparrow ,9^\uparrow (1,2)),\\
 &\quad 7^\uparrow (9^\uparrow (4,8^\uparrow ),5^\uparrow (1,x\langle a_{1}\rangle ,x\langle a_{2}\rangle ,2),5^\uparrow (4,x\langle a_{\mathrm{X1}}\rangle ,x\langle a_{\mathrm{X2}}\rangle ,8^\uparrow ),x,\\
 &\quad 5^\uparrow (3\cdot 1,x\langle a_{5}\rangle ,x\langle a_{6}\rangle ,3\cdot 2),5^\uparrow (3\cdot 4,x\langle a_{3}\rangle ,x\langle a_{4}\rangle ,3\cdot 8^\uparrow )),x^{=}\langle a^{N_{5}}_{6}\rangle ,0,0,\\
 &\quad 7^\uparrow (x^{=}\langle a^{N_{5}}_{3}\rangle ,x^{=}\langle a^{N_{5}}_{4}\rangle ,5^\uparrow (9^\uparrow (1,2),x\langle a_{7}\rangle ,x\langle a_{8}\rangle ,9^\uparrow (4,8^\uparrow )),x^{=}\langle a^{N_{5}}_{10,4}\rangle ,x^{=}\langle a^{N_{5}}_{8}\rangle ,\\
 &\quad x^{=}\langle a^{N_{5}}_{10,6}\rangle ),0)
\end{aligned}
$$

$$
\begin{aligned}
A_{\mathrm{D}} &=[5^\uparrow (x,x,x,1),1,2,5^\uparrow (x,x,x,2),4,8^\uparrow ,5^\uparrow (x,x,x,4),3\cdot 1,3\cdot 2,5^\uparrow (x,x,x,8^\uparrow ),3\cdot 4,3\cdot 8^\uparrow ,\\
 &\quad 5^\uparrow (x,x,x,3\cdot 1),9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),5^\uparrow (x,x,x,3\cdot 2),5^\uparrow (3\cdot 4,x\langle a_{3}\rangle ,x\langle a_{4}\rangle ,3\cdot 8^\uparrow ),\\
 &\quad 7^\uparrow (1,2,4,x,8^\uparrow ,3\cdot 1),5^\uparrow (x,x,x,9^\uparrow (1,2)),7^\uparrow (3\cdot 2,3\cdot 4,3\cdot 8^\uparrow ,x,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow )),\\
 &\quad 7^\uparrow (5^\uparrow (1,x\langle a_{1}\rangle ,x\langle a_{2}\rangle ,2),5^\uparrow (4,x\langle a_{\mathrm{X1}}\rangle ,x\langle a_{\mathrm{X2}}\rangle ,8^\uparrow ),5^\uparrow (3\cdot 1,x\langle a_{5}\rangle ,x\langle a_{6}\rangle ,3\cdot 2),x,\\
 &\quad 5^\uparrow (3\cdot 4,x\langle a_{3}\rangle ,x\langle a_{4}\rangle ,3\cdot 8^\uparrow ),5^\uparrow (9^\uparrow (1,2),x\langle a_{7}\rangle ,x\langle a_{8}\rangle ,9^\uparrow (4,8^\uparrow )))]\\
a_{17,\mathrm{D}} &=13^\uparrow (5^\uparrow (1,x\langle a_{1}\rangle ,x\langle a_{2}\rangle ,2),5^\uparrow (4,x\langle a_{\mathrm{X1}}\rangle ,x\langle a_{\mathrm{X2}}\rangle ,8^\uparrow ),5^\uparrow (3\cdot 1,x\langle a_{5}\rangle ,x\langle a_{6}\rangle ,3\cdot 2),\\
 &\quad 5^\uparrow (3\cdot 4,x\langle a_{4}\rangle ,x\langle a_{4}\rangle ,3\cdot 8^\uparrow ),5^\uparrow (9^\uparrow (1,2),x\langle a_{7}\rangle ,x\langle a_{8}\rangle ,9^\uparrow (4,8^\uparrow )),(11^\uparrow c_{7})_{\{6,7,9\}}[A_{\mathrm{D}}])
\end{aligned}
$$

$$
\begin{aligned}
a_{17} &=(a_{17,\alpha})+(a_{17,\beta})+(a_{17,\mathrm{C}})+(a_{17,\mathrm{D}}),\qquad F=19^\uparrow (a_{1:17},x)+361^\uparrow \cdot 1
\end{aligned}
$$

<a id="n9"></a>

### §4.9

$$
\begin{aligned}
a_{1:13} &=[2,4,8,16^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8,3\cdot 16^\uparrow ,9^\uparrow (1,2),9^\uparrow (4,8),5^\uparrow (1,2,4,8),5^\uparrow (16^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4)]\\
a_{14} &=5^\uparrow (3\cdot 8,3\cdot 16^\uparrow ,9^\uparrow (1,2),9^\uparrow (4,8))\\
a_{15:16} &=(7^\uparrow c_{2})[1,2,4,8,16^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8,3\cdot 16^\uparrow ,5^\uparrow (1,2,4,8),5^\uparrow (16^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4)]\\
a_{17} &=9^\uparrow (16^\uparrow ,0)+7^\uparrow ((9^\uparrow c_{5})_{+1}[1,2,4,8,16^\uparrow],5^\uparrow ((9^\uparrow c_{4})_{+1}[1,2,4,8]))\\
a_{18:20} &=[13^\uparrow (a_{1:12}),17^\uparrow (a_{1:16}),19^\uparrow (a_{1:18})],\qquad a_{21:22}=(11^\uparrow c_{2})[a_{1:20}]\\
F &=23^\uparrow (a_{1:22})
\end{aligned}
$$

<a id="n10"></a>

### §4.10

$$
\begin{aligned}
a_{1:6} &=[1,2,4,8,16^\uparrow ,3(4,2,1)]\\
a_{7:9} &=[3(8,3^\uparrow (8,4),3^\uparrow (2,1)),5(1,2,3(1,2,x),4,x),5(8,16^\uparrow ,3(4,8,x),5^\uparrow (1,2,4,8),x)]\\
a_{10} &=3(16^\uparrow ,3^\uparrow (16^\uparrow ,0),0)+5(3(x,3^\uparrow (x,16^\uparrow ),16^\uparrow ),\\
 &\quad 5^\uparrow (3(x,3^\uparrow (x,1),1),3(x,3^\uparrow (x,2),2),3(x,3^\uparrow (x,4),4),3(x,3^\uparrow (x,8),8)),3(x,3^\uparrow (x,1),x),\\
 &\quad 3(x,3^\uparrow (x,2),3^\uparrow (4,8)),x)\\
a_{11} &=11^\uparrow (a_{1:10}),\qquad a_{12:22}=(7\cdot \Box)\star a_{1:11}\\
a_{23:24} &=[19^\uparrow (a_{1:18}),23^\uparrow (a_{1:22})],\qquad a_{25:26}=(13^\uparrow c_{2})[a_{1:24}]
\end{aligned}
$$

$$
\begin{aligned}
a_{27:28} &=[17^\uparrow (a_{11:26}),49^\uparrow (a_{1:6})]\\
a_{29} &=49^\uparrow (a_{7:11},0)+17^\uparrow (a_{1:10},49^\uparrow \cdot (a_{1}),49^\uparrow \cdot (a_{2}),49^\uparrow \cdot (a_{3}),49^\uparrow \cdot (a_{4}),49^\uparrow \cdot (a_{5}),49^\uparrow \cdot (a_{6}))\\
F &=29^\uparrow (a_{2:29})
\end{aligned}
$$

<a id="n11"></a>

### §4.11

$$
\begin{aligned}
a_{29:30} &=[D_3(F^{N_{10}}),S_3(D_3(F^{N_{10}}))],\qquad F=31^\uparrow (a^{N_{10}}_{2:29},a_{29},a_{30})
\end{aligned}
$$

<a id="n12"></a>

### §4.12

$$
\begin{aligned}
a_{1:14} &=[1,2,4,8^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8^\uparrow ,9\cdot 1,9\cdot 2,9\cdot 4,9\cdot 8^\uparrow ,27^\uparrow (1,2),27^\uparrow (4,8^\uparrow )]\\
a_{15:16} &=[17^\uparrow (a_{1:5},x,x,a_{6:14}),\Sigma((19^\uparrow c_{1})_{\neg\{0,1,8\}}[a_{1:15}])]\\
a_{17:20} &=[5^\uparrow (a_{1},a_{2},0,a_{3}),5^\uparrow (a_{4},a_{5},0,a_{6}),5^\uparrow (a_{7},a_{8},0,a_{9}),5^\uparrow (a_{10},a_{11},0,a_{12})]\\
a_{21} &=5^\uparrow (a_{13},a_{14},0,a_{15}),\qquad P_{5}=5^\uparrow (a_{16},0,0,0)\\
a_{22:23} &=[23^\uparrow (x,a_{1:21}),13^\uparrow (a_{1:12})],\qquad a_{24,\mathrm{F1}}=5^\uparrow (a_{6},a_{8},x,a_{14})\\
a_{24,\mathrm{F2}} &=5^\uparrow (a_{10},a_{11},x,a_{15}),\qquad a_{24,\mathrm{F3}}=27^\uparrow (a_{1},a_{3})\\
a_{24,\mathrm{F4}} &=27^\uparrow (a_{2},a_{4}),\qquad a_{24,\mathrm{F5}}=17^\uparrow (a_{1:5},x,x,a_{6:14})
\end{aligned}
$$

$$
\begin{aligned}
a_{24,\mathrm{F6}} &=a_{16}\\
a_{24,\mathrm{P19}} &=\Sigma((19^\uparrow c_{1})_{\neg\{0,1,8\}}[5^\uparrow (a_{1},a_{3},x,a_{5}),5^\uparrow (a_{4},a_{7},x,a_{9}),5^\uparrow (a_{6},a_{12},x,a_{15}),a_{11},\\
 &\quad 5^\uparrow (a_{10},a_{13},x,a_{14}),a_{8},a_{5},a_{2},a_{13},a_{10},a_{7},a_{4},a_{1},5^\uparrow (a_{2},a_{8},x,a_{11}),a_{15}])\\
a_{24,\mathrm{F7}} &=23^\uparrow (x,a_{24,\mathrm{P19}},5^\uparrow (a_{3},a_{7},x,a_{15}),5^\uparrow (a_{5},a_{9},x,a_{12}),a_{11},5^\uparrow (a_{6},a_{11},x,a_{14}),a_{5},\\
 &\quad 5^\uparrow (a_{2},a_{4},x,a_{10}),a_{10},a_{4},5^\uparrow (a_{1},a_{8},x,a_{13}),a_{15},a_{9},a_{3},a_{14},a_{8},a_{2},a_{13},a_{7},a_{1},a_{12},a_{6})\\
a_{24,\mathrm{C1}} &=5^\uparrow (x,9\cdot 8^\uparrow ,x,8^\uparrow ),\qquad a_{24,\mathrm{C2}}=5^\uparrow (x,a_{1},x,a_{2})\\
a_{24,\mathrm{C3}} &=5^\uparrow (x,a_{3},x,a_{5}),\qquad a_{24,\mathrm{C4}}=5^\uparrow (x,a_{7},x,a_{9})
\end{aligned}
$$

$$
\begin{aligned}
a_{24,\mathrm{C5}} &=5^\uparrow (x,27^\uparrow (a_{2},a_{1}),x,(19^\uparrow c_{1})_{\neg\{0,1,8\}}[a_{13:15},a_{1:12}])\\
a_{24} &=(P_{5})+13^\uparrow (a_{24,\mathrm{F1}},a_{24,\mathrm{F2}},a_{24,\mathrm{F3}},a_{24,\mathrm{F4}},a_{24,\mathrm{F5}},a_{24,\mathrm{F6}},a_{24,\mathrm{F7}},a_{24,\mathrm{C1}},a_{24,\mathrm{C2}},a_{24,\mathrm{C3}},\\
 &\quad a_{24,\mathrm{C4}},a_{24,\mathrm{C5}})\\
a_{25} &=7^\uparrow (a_{9},a_{6},a_{21},a_{14},a_{24},a_{10}),\qquad a_{26}=7^\uparrow (a_{19},a_{18},a_{11},a_{13},a_{22},a_{7})\\
a_{27:28} &=(7^\uparrow c_{2})[a_{20},a_{23},a_{12},a_{8},a_{17},a_{15},a_{5},a_{2},a_{16},a_{3},a_{4},a_{1}]\\
a_{29} &=\Sigma((29^\uparrow c_{1})_{\neg\{4,5\}}[a_{1:26}]),\qquad a_{30}=\Sigma((31^\uparrow c_{1})_{\neg\{4,5\}}[a_{1:28}])\\
a_{31} &=11^\uparrow (x,x,a_{23},a_{24},a_{13},x,5^\uparrow (x,a_{1},x,a_{2}),a_{1},7^\uparrow (x,x,a_{1}),a_{6})
\end{aligned}
$$

$$
\begin{aligned}
a_{32} &=11^\uparrow (x,x,a_{3},a_{8},a_{11},x,5^\uparrow (x,a_{3},x,a_{4}),a_{27},7^\uparrow (x,x,a_{2}),a_{30})\\
a_{33} &=11^\uparrow (x,x,a_{15},a_{5},a_{25},x,5^\uparrow (x,a_{5},x,a_{6}),a_{22},7^\uparrow (x,x,a_{3}),a_{12})\\
a_{34} &=11^\uparrow (x,x,a_{26},a_{14},a_{9},x,5^\uparrow (x,a_{7},x,a_{8}),a_{16},7^\uparrow (x,x,a_{4}),a_{10})\\
a_{35} &=11^\uparrow (x,x,a_{7},a_{29},a_{4},x,5^\uparrow (x,a_{9},x,a_{10}),a_{2},7^\uparrow (x,x,a_{5}),a_{21})\\
F &=37^\uparrow (a_{2:35},0,0)
\end{aligned}
$$

<a id="n13"></a>

### §4.13

$$
\begin{aligned}
A &=[a^{N_{7}}_{1:15},a_{16:39}],\qquad a_{16:30}=(17\cdot \Box)\star a^{N_{7}}_{1:15}\\
a_{31:33} &=[23^\uparrow (a^{N_{7}}_{1:11},A_{16:26}),(a^{N_{7}}_{16}+23^\uparrow ((7\cdot \Box)\star [a^{N_{7}}_{1:11},A_{16:26}])),\\
 &\quad 29^\uparrow (x,a^{N_{7}}_{1:13},A_{16:28},a_{31})]\\
a_{34} &=((17\cdot a^{N_{7}}_{16})+29^\uparrow (x,(7\cdot \Box)\star [a^{N_{7}}_{1:13},A_{16:28},a_{31}]))\\
a_{35} &=31^\uparrow (A_{1:30})\\
a_{36} &=(289^\uparrow (a^{N_{7}}_{1:16})+31^\uparrow ((289^\uparrow c_{30})[a^{N_{7}}_{1:8},(5_{0}\cdot \Box)\star a^{N_{7}}_{1:8},(7_{1}\cdot \Box)\star a^{N_{7}}_{1:8},\\
 &\quad (5_{0}\cdot 7_{1}\cdot \Box)\star a^{N_{7}}_{1:6}]))
\end{aligned}
$$

$$
\begin{aligned}
a_{37:38} &=(19^\uparrow c_{2})[A_{1:36}],\qquad a_{39}=37^\uparrow (A_{1:36})\\
F &=41^\uparrow (A,0)
\end{aligned}
$$

<a id="n14"></a>

### §4.14

$$
\begin{aligned}
A &=[A^{N_{13}},a_{40}],\qquad a_{40}=41^\uparrow (x,A^{N_{13}}_{2:39},1)\\
F &=43^\uparrow (A,0,0)
\end{aligned}
$$

<a id="n15"></a>

### §4.15

$$
\begin{aligned}
A &=[1,2,a^{N_{8}}_{1:17},a_{20:46}],\qquad a_{20}=\Sigma((23^\uparrow c_{1})_{\neg\{0,4,5,9\}}[A_{1:18}])\\
a_{21:40} &=(19\cdot \Box)\star A_{1:20}\\
a_{41:46} &=[361^\uparrow (A_{1:18}),29^\uparrow (A_{1:28}),31^\uparrow (A_{1:30}),37^\uparrow (A_{1:36}),41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42})]\\
F &=47^\uparrow (A)
\end{aligned}
$$

<a id="n16"></a>

### §4.16

$$
\begin{aligned}
A &=[a^{N_{12}}_{1:16},a_{17:52}],\qquad a_{17:32}=(5^\uparrow c_{16})_{\{2\}}[A_{1:16}]\\
a_{33:37} &=(7^\uparrow c_{5})[A_{1:30}],\qquad a_{38:40}=(13^\uparrow c_{3})[A_{1:36}]\\
a_{41:44} &=[31^\uparrow (A_{1:30}),37^\uparrow (A_{1:36}),41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42})]\\
a_{45:46} &=(23^\uparrow c_{2})[A_{1:44}],\qquad a_{47}=47^\uparrow (A_{1:46})\\
a_{48:52} &=(11^\uparrow c_{5})_{+2}[A_{1:40}],\qquad F=53^\uparrow (A)
\end{aligned}
$$

<a id="n17"></a>

### §4.17

$$
\begin{aligned}
A &=[a^{N_{12}}_{1:35},a_{36:56}],\qquad a_{36:52}=(37^\uparrow c_{17})_{+34}[A_{1:34}]\\
a_{53:56} &=[41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42}),47^\uparrow (A_{1:46}),53^\uparrow (A_{1:52})]\\
F &=59^\uparrow (A,0,0)
\end{aligned}
$$

<a id="n18"></a>

### §4.18

$$
\begin{aligned}
A &=[A^{N_{14}},a_{41:60}],\qquad a_{41:60}=(43^\uparrow c_{20})_{+40}[A^{N_{14}}]\\
F &=61^\uparrow (A)
\end{aligned}
$$

<a id="n19"></a>

### §4.19

$$
\begin{aligned}
B &=[1,2,4,8,16^\uparrow (1)],\qquad C=[B,(3\cdot \Box)\star B,(9^\uparrow c_{5})[B]]\\
A &=[C,(5\cdot \Box)\star C,a_{31:66}],\qquad a_{31:33}=(25^\uparrow c_{3})[C_{1:12}]\\
a_{34} &=(25^\uparrow (C_{13:15})+7^\uparrow ((25^\uparrow c_{6})[C_{1:6}])),\qquad a_{35:39}=(7^\uparrow c_{5})[A_{1:30}]\\
a_{40:41} &=[37^\uparrow (A_{1:36}),41^\uparrow (A_{1:40})],\qquad a_{42:45}=(11^\uparrow c_{4})[A_{1:40}]\\
a_{46:47} &=[43^\uparrow (A_{1:42}),47^\uparrow (A_{1:46})],\qquad a_{48:49}=(23^\uparrow c_{2})[A_{1:44}]\\
a_{50:53} &=(13^\uparrow c_{4})[A_{1:48}],\qquad a_{54}=53^\uparrow (A_{1:52})\\
a_{55:57} &=(19^\uparrow c_{3})[A_{1:54}],\qquad a_{58:62}=(17^\uparrow c_{5})_{\neg\{2,5,8:10\}}[A_{1:55}]
\end{aligned}
$$

$$
\begin{aligned}
a_{63:64} &=(29^\uparrow c_{2})[A_{1:56}],\qquad a_{65:66}=(31^\uparrow c_{2})[A_{1:60}]\\
F &=67^\uparrow (A)
\end{aligned}
$$

<a id="n20"></a>

### §4.20

$$
\begin{aligned}
B &=[1,2,4,8^\uparrow (1)],\qquad C=[B,(3\cdot \Box)\star B,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow (1))]\\
D &=[C,(5\cdot \Box)\star C,a_{21:22}],\qquad A=[D,(7\cdot \Box)\star D,a_{45:79},F_{71},F_{73},F_{79}]\\
a_{21:22} &=(25^\uparrow c_{2})[C_{1:8}],\qquad a_{45:47}=(49^\uparrow c_{3})[D_{1:18}]\\
a_{48} &=47^\uparrow (A_{1:46}),\qquad a_{49:52}=(13^\uparrow c_{4})[A_{1:48}]\\
a_{53:57} &=(11^\uparrow c_{5})[A_{1:50}],\qquad a_{58}=53^\uparrow (A_{1:52})\\
a_{59:60} &=(29^\uparrow c_{2})[A_{1:56}],\qquad a_{61:62}=(31^\uparrow c_{2})[A_{1:60}]\\
a_{63:64} &=[59^\uparrow (A_{1:58}),61^\uparrow (A_{1:60})],\qquad a_{65:68}=(17^\uparrow c_{4})[A_{1:64}]
\end{aligned}
$$

$$
\begin{aligned}
a_{69:71} &=(23^\uparrow c_{3})[A_{1:66}],\qquad a_{72:73}=[41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42})]\\
a_{74:75} &=(37^\uparrow c_{2})[A_{1:72}],\qquad a_{76:79}=(19^\uparrow c_{4})[A_{1:72}]\\
F_{71} &=71^\uparrow (A_{1:70}),\qquad F_{73}=73^\uparrow (A_{1:72})\\
F_{79} &=79^\uparrow (A_{1:78}),\qquad F_{83}=83^\uparrow (A)\\
F &=(F_{71}+F_{73}+F_{79}+F_{83})
\end{aligned}
$$

<a id="n21"></a>

### §4.21

$$
\begin{aligned}
A &=[A^{N_{17}},a_{57:88}],\qquad a_{57:84}=(59^\uparrow c_{28})_{+56}[A^{N_{17}}]\\
a_{85:89} &=[61^\uparrow (A_{1:60}),67^\uparrow (A_{1:66}),71^\uparrow (A_{1:70}),73^\uparrow (A_{1:72}),79^\uparrow (A_{1:78})]\\
F &=89^\uparrow (A)
\end{aligned}
$$

<a id="n22"></a>

### §4.22

$$
\begin{aligned}
A_{\alpha} &=[A^{N_{13}},a_{\alpha,40:90}],\qquad A_{\beta}=[A^{N_{13}},a_{\beta,40:90}]\\
a_{\alpha,40:78} &=(41^\uparrow c_{39})_{\{39\}}[A^{N_{13}}]\\
a_{\alpha,79:85} &=[53^\uparrow (A_{\alpha,1:52}),59^\uparrow (A_{\alpha,1:58}),61^\uparrow (A_{\alpha,1:60}),67^\uparrow (A_{\alpha,1:66}),71^\uparrow (A_{\alpha,1:70}),73^\uparrow (A_{\alpha,1:72}),\\
 &\quad 79^\uparrow (A_{\alpha,1:78})]\\
a_{\alpha,86:87} &=(43^\uparrow c_{2})[A_{\alpha,1:84}],\qquad a_{\alpha,88:90}=[83^\uparrow (A_{\alpha,1:82}),89^\uparrow (A_{\alpha,1:88}),47^\uparrow (A_{\alpha,1:46})]\\
F_{97} &=97^\uparrow (A_{\alpha},(0)^{[6]}),\qquad a_{\beta,40:90}=a_{\alpha,40:90}\\
a_{\beta,91:105} &=(97^\uparrow c_{15})_{+90}[A_{\beta}],\qquad F_{101}=101(A_{\beta},a_{\beta,91:101})\\
F &=(F_{97}+F_{101})
\end{aligned}
$$

<a id="n23"></a>

### §4.23

$$
\begin{aligned}
B &=[a^{N_{7}}_{1:8}],\qquad C=[B,(5\cdot \Box)\star B,a_{17:20}]\\
A &=[C,(7\cdot \Box)\star C,a_{41:108}],\qquad a_{17:20}=(25^\uparrow c_{4})_{\{0,1\}}[B]\\
a_{41:43} &=(49^\uparrow c_{3})[C_{1:18}],\qquad a_{44:47}=(11^\uparrow c_{4})[A_{1:40}]\\
a_{48} &=41^\uparrow (A_{1:40}),\qquad a_{49:52}=(13^\uparrow c_{4})[A_{1:48}]\\
a_{53:54} &=[43^\uparrow (A_{1:42}),47^\uparrow (A_{1:46})],\qquad a_{55:108}=(17^\uparrow c_{54})_{\{15\}}[A_{1:54}]\\
F &=103^\uparrow (A_{1:102})
\end{aligned}
$$

### Complete tree

$$
\begin{aligned}
E_{40} &=(F^{N_{1}})+(F^{N_{2}}_{\mathrm{MAIN}})+(F^{N_{2}}_{\mathrm{EXTRA}})+(F^{N_{3}})+(F^{N_{4}}_{\mathrm{INITIAL}})+(F^{N_{4}}_{49})+(F^{N_{5}})+(F^{N_{6}})+(F^{N_{7}})+(F^{N_{8}})\\
 &\quad +(F^{N_{9}})+(F^{N_{10}})+(F^{N_{11}})+(F^{N_{12}})+(F^{N_{13}})+(F^{N_{14}})+(F^{N_{15}})+(F^{N_{16}})+(F^{N_{17}})+(F^{N_{18}})+(F^{N_{19}})\\
 &\quad +(F^{N_{20}})+(F^{N_{21}})+(F^{N_{22}})+(F^{N_{23}})
\end{aligned}
$$

### Fixed prefixes for Nielsen’s numerical notation

$W_n$ specifies the local word for the ordinary factor $n$. For a prefixed arrow, retain the word and single-exit placement specified in the table.

| Nielsen §4 | Binary settings | Other changes (later settings take precedence) |
|---|---|---|
| $1$–$4$ | Default | Use the words given in the expressions. |
| $5,6$ | In order: $B(00),B(01)$ | $a_3=0,\ a_9=b_{27}=20,\ a_{27}=b_{81}=200,\ t_{3^e}=1$. |
| $7,13,14,18,22,23$ | $T$ | Use $a_{17}=b_{289}=d$, with $14,18$ at $d=1$ and the remaining entries set to $0$. Use $t_{289}=15$. In §$7$ change to $b_{289}=\langle16\rangle,\ t_{289}=0$. In §$22$ add $a_{41}=\langle39\rangle$. In §$23$ change to $a_5=0,\ b_{49}=1$. |
| $8,9,15$ | In §$9$ use $B(010)$, otherwise $B(00)$ | $a_3=b_9=1,\ a_{19}=b_{361}=\langle17\rangle$. In §$8$ change to $b_{361}=\langle18\rangle,\ t_{361}=17$. |
| $10,11$ | In order: $B(100),B(101)$ | $a_7=b_{49}=0,\ t_{49}=5$. |
| $12,16,17,21$ | $B(00)$ | $a_3=2,\ a_9=b_{27}=21$. |
| $19$ | $B(110)$ | $a_3=b_9=1,\ a_5=b_{25}=2,\ t_{3^e}=1,\ t_{25}=3$. |
| Four summands of $20$ | $B(10)$ | Use $(d,f)=(0,1),(1,1),(2,1),(1,2)$ in order. Take $a_3=b_9=d,\ a_5=b_{25}=f,\ a_7=b_{49}=5$ for each summand. |

$$
a_{16}=b_{32}=1110,\quad a_3=b_9=1,\quad a_5=3,\quad
a_7=1,\quad b_{25}=0,\quad t_{3^e}=1 .
$$

<a id="m42"></a>

## Owens’s construction of minimum modulus 42

<a id="o1"></a>

### §3.1

$$
\begin{aligned}
F &=64^\uparrow,\qquad U=1
\end{aligned}
$$

<a id="o2"></a>

### §3.2

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=F^{N_{2}}_{\mathrm{MAIN}},\qquad F_{\mathrm{EXTRA}}=81^\uparrow (1,0)
\end{aligned}
$$

<a id="o3"></a>

### §3.3

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=5(16+32,3(0,0,3^\uparrow (4+8,0)+3^\uparrow (16,32^\uparrow ))+64^\uparrow ,3(64^\uparrow ,4+8+16+32,3^\uparrow (1,2)),0,\\
 &\quad 5(2_{1},4+8+16+32,3^\uparrow (1,2),3^\uparrow (32^\uparrow ,4+8+16)+64^\uparrow ,5^\uparrow (1,2,3^\uparrow (1,2),4^\uparrow )))\\
F_{\mathrm{X}} &=4+8+16+64^\uparrow\\
F_{125} &=5(0,0,0,0,5(0,0,0,5^\uparrow (3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,4),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,8),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,16^\uparrow ),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,0)),0))
\end{aligned}
$$

<a id="o4"></a>

### §3.4

$$
\begin{aligned}
F_{\mathrm{X16}} &=16,\qquad F_{\mathrm{X816}}=8+16\\
F_{\mathrm{X8}} &=8\\
F_{\alpha} &=32^\uparrow +3(3^\uparrow (8,0),0,3^\uparrow (x\langle F_{\mathrm{X8}}\rangle ,16^\uparrow ))+5(8,16^\uparrow ,3(3^\uparrow (x\langle F_{\mathrm{X8}}\rangle ,4),4,x\langle F_{\mathrm{X8}}\rangle ),\\
 &\quad 3(3^\uparrow (x\langle F_{\mathrm{X8}}\rangle ,8),8,x\langle F_{\mathrm{X8}}\rangle ),3(3^\uparrow (x\langle F_{\mathrm{X8}}\rangle ,16^\uparrow ),16^\uparrow ,x\langle F_{\mathrm{X8}}\rangle ))\\
F_{\mathrm{MAIN}} &=7^\uparrow (8+16,3^\uparrow (8,16^\uparrow )+32^\uparrow ,3(2_{1},2_{11},3^\uparrow (1,2))+3_{21}\cdot 2_{00},\\
 &\quad 5(x\langle F_{\mathrm{X16}}\rangle ,3(4,8+16,3^\uparrow (x\langle F_{\mathrm{X8}}\rangle ,4)),3(1,x\langle F_{\mathrm{X816}}\rangle ,x\langle F_{\mathrm{X816}}\rangle ),2_{1},125^\uparrow \cdot 3^\uparrow \cdot 4),\\
 &\quad 5(x\langle F_{\mathrm{X16}}\rangle ,8+16,3(3^\uparrow (1,2),x\langle F_{\mathrm{X816}}\rangle ,x\langle F_{\mathrm{X816}}\rangle ),5^\uparrow (1,2,3^\uparrow (1,2),4)+125^\uparrow \cdot 8^\uparrow ,\\
 &\quad 125^\uparrow \cdot 3^\uparrow \cdot 8),5(x\langle F_{\mathrm{X16}}\rangle ,F_{\alpha},3(2_{1},x\langle F_{\mathrm{X816}}\rangle ,x\langle F_{\mathrm{X816}}\rangle ),4,125^\uparrow \cdot 3^\uparrow \cdot 16^\uparrow ))
\end{aligned}
$$

<a id="o5"></a>

### §3.5

$$
\begin{aligned}
F &=F^{N_{5}}
\end{aligned}
$$

<a id="o6"></a>

### §3.6

$$
\begin{aligned}
F &=F^{N_{6}}
\end{aligned}
$$

<a id="o7"></a>

### §3.7

$$
\begin{aligned}
F_{\mathrm{X1}} &=1,\qquad F_{\mathrm{X2}}=2\\
a_{13} &=11^\uparrow (x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ,1,2,3\cdot 1,5^\uparrow (x\langle F_{\mathrm{X1}}\rangle ,x\langle F_{\mathrm{X2}}\rangle ,1,x\langle a^{N_{8}}_{1}\rangle ),5^\uparrow (x\langle a^{N_{8}}_{2}\rangle ,2,3\cdot 1,3\cdot 2),\\
 &\quad 3\cdot 2,7^\uparrow (x\langle F_{\mathrm{X1}}\rangle ,x\langle F_{\mathrm{X2}}\rangle ,1,2,x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ),9^\uparrow (1,2))\\
a_{14} &=11^\uparrow (x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ,4,8^\uparrow ,3\cdot 4,5^\uparrow (x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ,4,x\langle a^{N_{8}}_{1}\rangle ),\\
 &\quad 5^\uparrow (x\langle a^{N_{8}}_{2}\rangle ,8^\uparrow ,3\cdot 4,3\cdot 8^\uparrow ),3\cdot 8^\uparrow ,7^\uparrow (x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ,4,8^\uparrow ,x\langle a^{N_{8}}_{1}\rangle ,x\langle a^{N_{8}}_{2}\rangle ),9^\uparrow (4,8^\uparrow ))\\
a_{17} &=a^{N_{8}}_{17},\qquad F=17^\uparrow (a^{N_{8}}_{1:12},a_{13:14},a^{N_{8}}_{15},a_{17})
\end{aligned}
$$

<a id="o8"></a>

### §3.8

$$
\begin{aligned}
a_{1:4} &=[1,2,4,8^\uparrow ],\qquad a_{5:8}=(5\cdot \Box)\star a_{1:4}\\
a_{9:10} &=[25^\uparrow (a_{1:4}),11^\uparrow (a_{1:9},x)],\qquad a_{11:15}=(3^\uparrow c_{5})[a_{1:10}]\\
a_{16:18} &=[13^\uparrow (a_{1:12}),17^\uparrow (a_{1:16}),7^\uparrow (1,2,3(x,1,x),4,8^\uparrow ,3^\uparrow (2,4))]\\
a_{19:20} &=(7^\uparrow c_{2})_{+5}[a_{9:10}],\qquad F_{\mathrm{HOLE}}=4\cdot 5\\
F_{\mathrm{RAW}} &=19^\uparrow (a_{3:20}),\qquad F=\operatorname{loc}(F_{\mathrm{RAW}},F_{\mathrm{HOLE}})
\end{aligned}
$$

<a id="o9"></a>

### §3.9

$$
\begin{aligned}
F &=F^{N_{9}}
\end{aligned}
$$

<a id="o10"></a>

### §3.10

$$
\begin{aligned}
a_{1:7} &=[1,2,4,8^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4],\qquad a_{8:10}=[3\cdot 8^\uparrow ,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow )]\\
a_{11:15} &=(5 c_{5})_{\{1,2\}}[a_{1:10}]\\
a_{16:18} &=[25^\uparrow (1,2,4,8^\uparrow )+25^\uparrow (3\cdot 1,3\cdot 2,3\cdot 4,3\cdot 8^\uparrow ),17^\uparrow (a_{1:16}),7^\uparrow ((x)^{[3]},5\cdot 1,5\cdot 2,5\cdot 4)\\
 &\quad +7^\uparrow (1,2,(x)^{[4]})]\\
a_{19} &=7^\uparrow ((x)^{[3]},5\cdot 8^\uparrow ,5\cdot 3\cdot 1,5\cdot 3\cdot 2)+7^\uparrow (4,8^\uparrow ,(x)^{[4]})\\
a_{20} &=7^\uparrow ((x)^{[3]},5\cdot 3\cdot 4,5\cdot 3\cdot 8^\uparrow ,25^\uparrow (1,2,4,8^\uparrow ))+7^\uparrow (3\cdot 1,3\cdot 2,(x)^{[4]})\\
a_{21} &=25^\uparrow (9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),x,x)+7^\uparrow ((x)^{[3]},25^\uparrow (x,x,3\cdot 1,3\cdot 2),25^\uparrow (x,x,3\cdot 4,3\cdot 8^\uparrow ),\\
 &\quad 25^\uparrow (x,x,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow )))+7^\uparrow (3\cdot 4,3\cdot 8^\uparrow ,(x)^{[4]})
\end{aligned}
$$

$$
\begin{aligned}
a_{22:23} &=(11^\uparrow c_{2})[a_{1:20}],\qquad a_{24}=23^\uparrow (a_{1:22})\\
a_{25:26} &=(13^\uparrow c_{2})[a_{1:24}],\qquad a_{27:28}=(19^\uparrow c_{2})_{\{0:12\}}[a_{1:26}]\\
a_{29} &=7^\uparrow ((x)^{[3]},5\cdot 9^\uparrow (1,2),5\cdot 9^\uparrow (4,8^\uparrow ),a_{17})+7^\uparrow (9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),(x)^{[4]})\\
F &=29^\uparrow (a_{2:29})
\end{aligned}
$$

<a id="o11"></a>

### §3.11

$$
\begin{aligned}
a_{1:7} &=[1,2,4,8^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4],\qquad a_{8:14}=[3\cdot 8^\uparrow ,9\cdot 1,9\cdot 2,9\cdot 4,9\cdot 8^\uparrow ,27^\uparrow (1,2),27^\uparrow (4,8^\uparrow )]\\
F_{\mathrm{C}} &=5^\uparrow (27^\uparrow (1,2),27^\uparrow (4,8^\uparrow ),x,x),\qquad a_{15:17}=(5^\uparrow c_{3})[a_{1:12}]\\
a_{18:20} &=(7^\uparrow c_{3})_{\{0:4\}}[a_{1:15}]\\
a_{21} &=F_{\mathrm{C}}+7^\uparrow (5^\uparrow (x,x,3\cdot 1,3\cdot 2),5^\uparrow (x,x,3\cdot 4,3\cdot 8^\uparrow ),x,5^\uparrow (x,x,9\cdot 1,9\cdot 2),5^\uparrow (x,x,9\cdot 4,9\cdot 8^\uparrow ),\\
 &\quad 5^\uparrow (x,x,27^\uparrow (1,2),27^\uparrow (4,8^\uparrow )))\\
a_{22:24} &=(11^\uparrow c_{3})_{\{0:6\}}[a_{1:21}],\qquad a_{25:26}=(13^\uparrow c_{2})[a_{1:24}]\\
a_{27:28} &=(17^\uparrow c_{2})_{\{0:12\}}[a_{1:26}],\qquad a_{29:31}=[19^\uparrow (a_{1:18}),23^\uparrow (a_{1:22}),29^\uparrow (a_{1:28})]
\end{aligned}
$$

$$
\begin{aligned}
F &=31^\uparrow (a_{2:31})
\end{aligned}
$$

<a id="o12"></a>

### §3.12

$$
\begin{aligned}
a_{1:7} &=[1,2,4,8,16^\uparrow ,3(1,2,0),3(4,8,0)]\\
a_{8:9} &=[3(3^\uparrow (1,2),3^\uparrow (4,8),0),3(16^\uparrow ,0,0)+5\cdot 3(0,16^\uparrow ,0)]\\
a_{10:17} &=(5\cdot \Box)\star a_{1:8},\qquad a_{18:19}=(25^\uparrow c_{2})[a_{1:8}]\\
a_{20:25} &=(7^\uparrow c_{6})_{\{0:2\}}[a_{1:18}],\qquad a_{26:27}=(13^\uparrow c_{2})[a_{1:24}]\\
a_{28:29} &=(19^\uparrow c_{2})_{\{0:12\}}[a_{1:26}],\qquad a_{30:31}=[29^\uparrow (a_{1:28}),31^\uparrow (a_{1:30})]\\
a_{32:34} &=(11^\uparrow c_{3})[a_{1:30}],\qquad a_{35:36}=(17^\uparrow c_{2})[a_{1:32}]\\
a_{37} &=23^\uparrow (a_{1:22}),\qquad F=37^\uparrow (a_{2:37})
\end{aligned}
$$

<a id="o13"></a>

### §3.13

$$
\begin{aligned}
a_{1:7} &=[1,2,4,8^\uparrow ,3\cdot 1,3\cdot 2,3\cdot 4],\qquad a_{8:12}=[3\cdot 8^\uparrow ,9^\uparrow (1,2),9^\uparrow (4,8^\uparrow ),11^\uparrow (a_{1:10}),13^\uparrow (a_{1:11},x)]\\
a_{13:24} &=(5\cdot \Box)\star a_{1:12},\qquad a_{25:27}=(25^\uparrow c_{3})[a_{1:12}]\\
a_{28:29} &=(19^\uparrow c_{2})_{\{0:12\}}[a_{1:26}],\qquad a_{30}=29^\uparrow (a_{1:28})\\
a_{31:36} &=(7^\uparrow c_{6})_{\{0:4\}}[a_{1:30}],\qquad a_{37}=31^\uparrow (a_{1:30})\\
a_{38:39} &=(17^\uparrow c_{2})[a_{1:32}],\qquad a_{40}=37^\uparrow (a_{1:36})\\
a_{41:42} &=(23^\uparrow c_{2})_{\{0:18\}}[a_{1:38}],\qquad F=41^\uparrow (a_{2:41})
\end{aligned}
$$

<a id="o14"></a>

### §3.14

$$
\begin{aligned}
a_{1:4} &=[1,2,4,8^\uparrow ],\qquad a_{5:8}=(5\cdot \Box)\star a_{1:4}\\
a_{9:10} &=[25^\uparrow (a_{1:4}),11^\uparrow (a_{1:9},x)],\qquad a_{11:20}=(3\cdot \Box)\star a_{1:10}\\
a_{21:25} &=(9^\uparrow c_{5})[a_{1:10}],\qquad a_{26:30}=(7^\uparrow c_{5})_{\{0:4\}}[a_{1:25}]\\
a_{31:32} &=[31^\uparrow (a_{1:30}),29^\uparrow (a_{1:28})],\qquad a_{33:34}=(17^\uparrow c_{2})[a_{1:32}]\\
a_{35:36} &=[23^\uparrow (a_{1:22}),37^\uparrow (a_{1:35},x)],\qquad a_{37:39}=(13^\uparrow c_{3})[a_{1:36}]\\
a_{40:42} &=(19^\uparrow c_{3})_{\{0:12\}}[a_{1:39}],\qquad F=43^\uparrow (a_{1:42})
\end{aligned}
$$

<a id="o15"></a>

### §3.15

$$
\begin{aligned}
a_{1:25} &=a^{O_{14}}_{1:25},\qquad F_{\mathrm{25p},1:4}=(25\cdot \Box)\star a^{O_{14}}_{1:4}\\
F_{\mathrm{25p},5} &=125^\uparrow (a^{O_{14}}_{1:4}),\qquad a_{26:27}=(7^\uparrow c_{2})_{\{0:3\}}[a_{1:8}]\\
a_{28:31} &=(7^\uparrow c_{4})_{\{0:3\}}[a_{10:25}],\qquad a_{32}=7^\uparrow (F_{\mathrm{25p},1:4},x,x)\\
a_{33:34} &=(17^\uparrow c_{2})[a_{1:32}],\qquad a_{35:36}=[29^\uparrow (a_{1:28}),31^\uparrow (a_{1:30})]\\
a_{37:39} &=(13^\uparrow c_{3})[a_{1:36}],\qquad a_{40:42}=(19^\uparrow c_{3})_{\{0:12\}}[a_{1:39}]\\
a_{43:44} &=[41^\uparrow (a_{1:40}),43^\uparrow (a_{1:42})],\qquad a_{45:46}=(23^\uparrow c_{2})[a_{1:44}]\\
F &=47^\uparrow (a_{1:46})
\end{aligned}
$$

<a id="o16"></a>

### §3.16

$$
\begin{aligned}
a_{1:4} &=[1,2,4,8^\uparrow ],\qquad a_{5:8}=(3\cdot \Box)\star a_{1:4}\\
a_{9:16} &=(5\cdot \Box)\star a_{1:8},\qquad a_{17:24}=(25\cdot \Box)\star a_{1:8}\\
a_{25:26} &=(125^\uparrow c_{2})[a_{1:8}],\qquad a_{27:28}=(19^\uparrow c_{2})_{\{0:12\}}[a_{1:26}]\\
a_{29:30} &=[29^\uparrow (a_{1:28}),31^\uparrow (a_{1:29},x)],\qquad a_{31:36}=(7^\uparrow c_{6})_{\{0:4\}}[a_{1:30}]\\
a_{37:39} &=(13^\uparrow c_{3})[a_{1:36}],\qquad a_{40}=37^\uparrow (a_{1:36})\\
a_{41:44} &=(11^\uparrow c_{4})[a_{1:40}],\qquad a_{45:47}=[41^\uparrow (a_{1:40}),43^\uparrow (a_{1:42}),47^\uparrow (a_{1:46})]\\
a_{48:49} &=(23^\uparrow c_{2})[a_{1:44}],\qquad a_{50:52}=(17^\uparrow c_{3})[a_{1:48}]
\end{aligned}
$$

$$
\begin{aligned}
F &=53^\uparrow (a_{1:52})
\end{aligned}
$$

<a id="o17"></a>

### §3.17

$$
\begin{aligned}
a_{1:5} &=[1,2,4,8,16^\uparrow ],\qquad a_{6:10}=(3\cdot \Box)\star a_{1:5}\\
a_{11:12} &=(9^\uparrow c_{2})[a_{1:4}],\qquad a_{13:24}=(5\cdot \Box)\star a_{1:12}\\
a_{25} &=5\cdot 9^\uparrow (16^\uparrow ,0)+9^\uparrow (0,16^\uparrow ),\qquad a_{26:28}=(25^\uparrow c_{3})[a_{1:12}]\\
a_{29:30} &=[29^\uparrow (a_{1:28}),23^\uparrow (a_{1:22})],\qquad a_{31:40}=(7^\uparrow c_{10})_{\{0:2\}}[a_{1:30}]\\
a_{41} &=41^\uparrow (a_{1:40}),\qquad a_{42:45}=(11^\uparrow c_{4})[a_{1:40}]\\
a_{46:48} &=[43^\uparrow (a_{1:42}),47^\uparrow (a_{1:46}),37^\uparrow (a_{1:36})],\qquad a_{49:51}=(17^\uparrow c_{3})[a_{1:48}]\\
a_{52:55} &=(13^\uparrow c_{4})[a_{1:48}],\qquad a_{56:58}=(19^\uparrow c_{3})_{\{0:12\}}[a_{1:39}]
\end{aligned}
$$

$$
\begin{aligned}
F &=59^\uparrow (a_{1:58})
\end{aligned}
$$

<a id="o18"></a>

### §3.18

$$
\begin{aligned}
a_{1:28} &=a^{O_{17}}_{1:28},\qquad a_{29:30}=[29^\uparrow (a_{1:28}),31^\uparrow (a_{1:29},x)]\\
a_{31:39} &=(7^\uparrow c_{9})_{\{0:2\}}[a_{1:27}],\qquad a_{40:42}=(19^\uparrow c_{3})_{\{0:12\}}[a_{1:39}]\\
a_{43:45} &=[37^\uparrow (a_{1:36}),41^\uparrow (a_{1:40}),43^\uparrow (a_{1:42})],\qquad a_{46:47}=(23^\uparrow c_{2})[a_{1:44}]\\
a_{48} &=47^\uparrow (a_{1:46}),\qquad a_{49:51}=(17^\uparrow c_{3})[a_{1:48}]\\
a_{52:55} &=(13^\uparrow c_{4})[a_{1:48}],\qquad a_{56}=53^\uparrow (a_{1:52})\\
a_{57:62} &=(11^\uparrow c_{6})_{\{0:8\}}[a_{1:54}],\qquad a_{63}=59^\uparrow (a_{1:58})\\
F_{61} &=61^\uparrow (a_{1:60}),\qquad F_{\mathrm{61A}}=61^\uparrow (a_{1:30},(x)^{[30]})
\end{aligned}
$$

$$
\begin{aligned}
F_{\mathrm{61B}} &=61^\uparrow ((x)^{[30]},a_{31:60}),\qquad F_{\mathrm{59p},1:26}=(59\cdot \Box)\star a_{1:26}\\
F_{89} &=89^\uparrow (a_{1:62},F_{\mathrm{59p},1:26}),\qquad F_{67}=67^\uparrow (a_{1:63},F_{\mathrm{61A}},F_{\mathrm{61B}})
\end{aligned}
$$

$$
89^\uparrow(A_1,\ldots,A_{63},LA_1,\ldots,LA_{25}).
$$

<a id="o19"></a>

### §3.19

$$
\begin{aligned}
a_{1:6} &=[1,2,4,8,16^\uparrow ,7^\uparrow (a_{1:5},x)],\qquad a_{7:12}=(3\cdot \Box)\star a_{1:6}\\
a_{13:18} &=(9^\uparrow c_{6})_{\{0\}}[a_{1:6}],\qquad a_{19:20}=[17^\uparrow (a_{1:16}),19^\uparrow (a_{1:18})]\\
a_{21:22} &=(11^\uparrow c_{2})[a_{1:20}],\qquad a_{23:24}=(13^\uparrow c_{2})_{\{0:10\}}[a_{1:22}]\\
a_{25:48} &=(5\cdot \Box)\star a_{1:24},\qquad a_{49:54}=(25^\uparrow c_{6})[a_{1:24}]\\
a_{55:60} &=[53^\uparrow (a_{1:52}),47^\uparrow (a_{1:46}),43^\uparrow (a_{1:42}),41^\uparrow (a_{1:40}),59^\uparrow (a_{1:58}),37^\uparrow (a_{1:36})]\\
a_{61:62} &=(31^\uparrow c_{2})[a_{1:60}],\qquad a_{63}=61^\uparrow (a_{1:60})\\
a_{64:66} &=(23^\uparrow c_{3})_{\{0:20\}}[a_{1:63}],\qquad a_{67:69}=(29^\uparrow c_{3})_{\{0:21\}}[a_{1:66}]
\end{aligned}
$$

$$
\begin{aligned}
a_{70} &=67^\uparrow (a_{1:66}),\qquad F_{71}=71^\uparrow (a_{1:70})\\
F_{\mathrm{71A}} &=71^\uparrow (a_{1:35},(x)^{[35]}),\qquad F_{\mathrm{71B}}=71^\uparrow ((x)^{[35]},a_{36:70})\\
F_{73} &=73^\uparrow (a_{1:70},F_{\mathrm{71A}},F_{\mathrm{71B}})
\end{aligned}
$$

<a id="o20"></a>

### §3.20

$$
\begin{aligned}
a_{1:7} &=[1,2,4,8,16,32,64^\uparrow ],\qquad a_{8:14}=(3^\uparrow c_{7})_{\{0\}}[a_{1:7}]\\
a_{15:21} &=(7^\uparrow c_{7})_{\{0,1\}}[a_{1:14}],\qquad a_{22:42}=(5\cdot \Box)\star a_{1:21}\\
a_{43:47} &=(25^\uparrow c_{5})[a_{1:20}],\qquad a_{48}=47^\uparrow (a_{1:46})\\
a_{49:51} &=(17^\uparrow c_{3})[a_{1:48}],\qquad a_{52:56}=(11^\uparrow c_{5})[a_{1:50}]\\
a_{57:58} &=(29^\uparrow c_{2})[a_{1:56}],\qquad a_{59:61}=[59^\uparrow (a_{1:58}),53^\uparrow (a_{1:52}),61^\uparrow (a_{1:60})]\\
a_{62:63} &=(31^\uparrow c_{2})[a_{1:60}],\qquad a_{64:68}=(13^\uparrow c_{5})[a_{1:60}]\\
a_{69} &=67^\uparrow (a_{1:66}),\qquad a_{70:72}=(23^\uparrow c_{3})[a_{1:66}]
\end{aligned}
$$

$$
\begin{aligned}
a_{73:76} &=(19^\uparrow c_{4})[a_{1:72}],\qquad a_{77:78}=[71^\uparrow (a_{1:70}),73^\uparrow (a_{1:72})]\\
F_{79} &=79^\uparrow (a_{1:78}),\qquad a_{79:80}=[F_{79},43^\uparrow (a_{1:42})]\\
a_{81:82} &=(41^\uparrow c_{2})[a_{1:80}],\qquad F_{83}=83^\uparrow (a_{1:82})
\end{aligned}
$$

### Complete tree

$$
\begin{aligned}
E_{42} &=F^{O_{1}}+F^{O_{2}}_{\mathrm{MAIN}}+F^{O_{2}}_{\mathrm{EXTRA}}+F^{O_{3}}_{\mathrm{MAIN}}+F^{O_{3}}_{125}+F^{O_{4}}_{\mathrm{MAIN}}+F^{O_{5}}+F^{O_{6}}+F^{O_{7}}+F^{O_{8}}+F^{O_{9}}+F^{O_{10}}+F^{O_{11}}+F^{O_{12}}\\
 &\quad +F^{O_{13}}+F^{O_{14}}+F^{O_{15}}+F^{O_{16}}+F^{O_{17}}+F^{O_{18}}_{61}+F^{O_{18}}_{89}+F^{O_{18}}_{67}+F^{O_{19}}_{71}+F^{O_{19}}_{73}+F^{O_{20}}_{79}+F^{O_{20}}_{83}
\end{aligned}
$$

<a id="m44"></a>

## Bijiachen’s construction of minimum modulus 44

### Third input of the seven-way arrow

$$
\begin{aligned}
i_{1:3} &=[8+16,3^\uparrow (8,16^\uparrow )+32^\uparrow ,3(0,2_{11},3^\uparrow (1,2))+3_{21}\cdot 2_{00}]\\
i_{4} &=5(x\langle F^{O_{4}}_{\mathrm{X16}}\rangle ,3(4,8+16,3^\uparrow (x\langle F^{O_{4}}_{\mathrm{X8}}\rangle ,4)),3(1,x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ,x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ),2_{1},125^\uparrow \cdot 3^\uparrow \cdot 4)\\
i_{5} &=5(x\langle F^{O_{4}}_{\mathrm{X16}}\rangle ,8+16,3(3^\uparrow (1,2),x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ,x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ),5^\uparrow (1,2,3^\uparrow (1,2),4)+125^\uparrow \cdot 8^\uparrow ,\\
 &\quad 125^\uparrow \cdot 3^\uparrow \cdot 8)\\
i_{6} &=5(x\langle F^{O_{4}}_{\mathrm{X16}}\rangle ,F^{O_{4}}_{\alpha},3(2_{1},x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ,x\langle F^{O_{4}}_{\mathrm{X816}}\rangle ),4,125^\uparrow \cdot 3^\uparrow \cdot 16^\uparrow )\\
G_{7} &=7(i_{1:6},0)+49^\uparrow (i_{1:2},1,i_{4:6})
\end{aligned}
$$

### Seven small patches for modulus 42

$$
\begin{aligned}
r_{1:4} &=[49^\uparrow \cdot 2,49^\uparrow \cdot 3,49^\uparrow \cdot (3\cdot 2),49^\uparrow \cdot 9^\uparrow (1,2)],\qquad r_{\mathrm{5A}}=49^\uparrow \cdot 4\\
r_{\mathrm{5B}} &=49^\uparrow \cdot (3\cdot 4),\qquad r_{6}=49^\uparrow \cdot 5
\end{aligned}
$$

### The 112 inputs shared by six cells

$$
\begin{aligned}
A_{1:4} &=[1,2,4,8^\uparrow ],\qquad A_{5:8}=(3\cdot \Box)\star A_{1:4}\\
A_{9:10} &=(9^\uparrow c_{2})[A_{1:4}],\qquad A_{11:20}=(7\cdot \Box)\star A_{1:10}\\
A_{21:30} &=(49^\uparrow \cdot \Box)\star A_{1:10},\qquad A_{31:60}=(5\cdot \Box)\star A_{1:30}\\
A_{61:67} &=(25^\uparrow c_{7})[A_{1:28}],\qquad A_{68:73}=(11^\uparrow c_{6})[A_{1:60}]\\
A_{74:79} &=(13^\uparrow c_{6})[A_{1:72}],\qquad A_{80:83}=(17^\uparrow c_{4})[A_{1:64}]\\
A_{84:87} &=(19^\uparrow c_{4})[A_{1:72}],\qquad A_{88:90}=(23^\uparrow c_{3})[A_{1:66}]\\
A_{91:93} &=(29^\uparrow c_{3})[A_{1:84}],\qquad A_{94:96}=(31^\uparrow c_{3})[A_{1:90}]
\end{aligned}
$$

$$
\begin{aligned}
A_{97:98} &=(37^\uparrow c_{2})[A_{1:72}],\qquad A_{99:100}=(41^\uparrow c_{2})[A_{1:80}]\\
A_{101:102} &=(43^\uparrow c_{2})[A_{1:84}],\qquad A_{103:104}=(47^\uparrow c_{2})[A_{1:92}]\\
A_{105:106} &=(53^\uparrow c_{2})[A_{1:104}]\\
A_{107:112} &=[59^\uparrow (A_{1:58}),61^\uparrow (A_{1:60}),67^\uparrow (A_{1:66}),71^\uparrow (A_{1:70}),73^\uparrow (A_{1:72}),79^\uparrow (A_{1:78})]\\
Q_{97} &=97^\uparrow (A_{1:96}),\qquad Q_{101}=101^\uparrow (A_{1:100})\\
Q_{103} &=103^\uparrow (A_{1:102}),\qquad Q_{107}=107^\uparrow (A_{1:106})\\
Q_{109} &=109^\uparrow (A_{1:108}),\qquad Q_{113}=113^\uparrow (A_{1:112})
\end{aligned}
$$

### The 88 inputs for the 89-way arrow

$$
\begin{aligned}
B_{1:3} &=[1,2,4^\uparrow ],\qquad B_{4:6}=(7\cdot \Box)\star B_{1:3}\\
B_{7:9} &=(49^\uparrow \cdot \Box)\star B_{1:3},\qquad B_{10:18}=(5\cdot \Box)\star B_{1:9}\\
B_{19:27} &=(25\cdot \Box)\star B_{1:9},\qquad B_{28:29}=(125^\uparrow c_{2})[B_{1:8}]\\
B_{30:58} &=(3\cdot \Box)\star B_{1:29},\qquad B_{59:72}=(9^\uparrow c_{14})[B_{1:28}]\\
B_{73:79} &=(11^\uparrow c_{7})[B_{1:70}],\qquad B_{80:85}=(13^\uparrow c_{6})[B_{1:72}]\\
B_{86:88} &=(17^\uparrow c_{3})[B_{1:48}],\qquad Q_{89}=89^\uparrow (B_{1:88})
\end{aligned}
$$

### Replacing the unit input of the 43-way arrow

$$
\begin{aligned}
G_{43} &=43^\uparrow (a^{O_{14}}_{2:42},41^\uparrow (a^{O_{14}}_{2:41}))
\end{aligned}
$$

### Freeing the 89-way arrow

$$
\begin{aligned}
G_{127} &=127^\uparrow (a^{O_{18}}_{1:62},F^{O_{18}}_{\mathrm{59p},1:26},(x\langle U^{O_{1}}\rangle)^{[38]})
\end{aligned}
$$

$$
\widehat G_{127}=127^\uparrow\bigl(V,(L\cdot\Box)\star V\bigr).
$$

### Union of the modulus 42 patches

$$
\begin{aligned}
R &=r_{1}+r_{2}+r_{3}+r_{4}+r_{\mathrm{5A}}+r_{\mathrm{5B}}+r_{6}+Q_{97}+Q_{101}+Q_{103}+Q_{107}+Q_{109}+Q_{113}+Q_{89}
\end{aligned}
$$

### Complete tree

$$
\begin{aligned}
E_{44} &=F^{O_{1}}+F^{O_{2}}_{\mathrm{MAIN}}+F^{O_{2}}_{\mathrm{EXTRA}}+F^{O_{3}}_{\mathrm{MAIN}}+F^{O_{3}}_{125}+G_{7}+R+F^{O_{5}}+F^{O_{6}}+F^{O_{7}}+F^{O_{8}}+F^{O_{9}}+F^{O_{10}}+F^{O_{11}}+F^{O_{12}}+F^{O_{13}}\\
 &\quad +G_{43}+F^{O_{15}}+F^{O_{16}}+F^{O_{17}}+F^{O_{18}}_{61}+G_{127}+F^{O_{18}}_{67}+F^{O_{19}}_{71}+F^{O_{19}}_{73}+F^{O_{20}}_{79}+F^{O_{20}}_{83}
\end{aligned}
$$

<a id="finite"></a>

## Finite completion

$$
q_j\,p_{v|_{h+1+j}},\qquad 0\le j<q .
$$

The modulus $44$ construction replaces the two old classes by seven small patches and seven additional branches. The substitution is verified relative to the chosen Owens input. Nine absolute positions in that input remain to be checked. The separately verified fixed-branch variant of Owens's construction uses a different placement. [Verification scope](README.md)

To finish a tree, truncate each outermost arrow and cover its tail with a new prime. Give different residues on the new axis distinct depths among the tail’s ancestors on the old axis. Choose these depths beyond those used for previous patches on that axis, and retain the indicated minimum-modulus leaf. Repeat on each remaining inner arrow. The finite family preserves distinctness of moduli, and coverage almost everywhere becomes coverage of every atom.

Run the transcription check from the repository root with a C++23 compiler available.

~~~sh
python -B verifier/checks/read_construction_tables.py
~~~

[Nielsen, §4](https://doi.org/10.1016/j.jnt.2008.09.016) · [Owens, §3](https://scholarsarchive.byu.edu/etd/4329/) · [Bijiachen’s archived construction, page 19](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=19>)
