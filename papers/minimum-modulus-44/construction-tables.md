# 附录　三个最小模数构造的递归式

本附录给出 Nielsen 的 $40$、Owens 的 $42$ 及毕嘉宸的 $44$ 三套构造的有序输入。前两篇保留原论文的节号，每节的 $F$ 给出添入的类，末尾的 $E$ 从根合并各节。第三篇只定义换入的子式，在 $E_{44}$ 中逐项指明沿用哪些旧块。

[Nielsen 的 23 节](#m40) · [Owens 的 20 节](#m42) · [毕嘉宸的替换](#m44) · [有限收尾](#finite) · [论文概览](README_CN.md) · [English tables and guide](construction-tables-en.md)

<a id="notation"></a>

## 读一个复制式

Nielsen §4.14 的四十三叉有四十个入口已被前序覆盖。到了 §4.18，要在余下两个出口分别放一项。若四十个旧输入依次为 $a_1,\ldots,a_{40}$，则

$$
(43^\uparrow c_{20})_{+40}[a_{1:40}]
=\bigl(43^\uparrow(x^{[40]},a_1,a_2),\ldots,
       43^\uparrow(x^{[40]},a_{39},a_{40})\bigr).
$$

左端是乘积树记号 $Qcm$ 取 $Q=43^\uparrow$、$m=20$ 的情形。它占二十个外层位置。进入每个位置后，按新路径读取所复制的子式。以下各表的分支从 $0$ 编号，为与原论文对读，表项从 $1$ 编号。

| 记号 | 展开规则 |
|---|---|
| $p_w,\ AB,\ A+B$ | $p_w$ 是素数 $p$ 轴上的前缀。同轴相邻按顺序拼接，异轴取交，$+$ 从同一前缀并列输出。$1$ 输出当前类，$0$ 留空。 |
| $p(A_0,\ldots,A_{p-1})$，$p^\uparrow(A_0,\ldots,A_{p-2})$ | 普通分叉把 $A_j$ 放在第 $j$ 支；箭头把它放在每个前缀 $(p-1)^k j$ 处，$k\ge0$。写作 $p^e$ 的单项取当前背景下一个长 $e$ 的词；$(p^e)^\uparrow$ 在一个长 $e-1$ 的前缀内再作箭头。二进裸箭头以 $1$ 为输入。奇素数上的单项 $(p^e)^\uparrow\cdot A$ 只向所指的一个出口放 $A$。 |
| $a_{s:t}$，$[A,B,\ldots]$，$T^{[n]}$ | $a_{s:t}$ 顺序插入 $a_s$ 到 $a_t$，两端均计，从 $1$ 数。方括号合成有序表，$T^{[n]}$ 连续插入 $n$ 项。左边写区间即逐项定义，行内从左到右取值。 |
| $(Q c_m)[V]$ | 顺读 $V$，等分为 $m$ 个连续组，每组放进一个 $Q$。下标 $+r$ 表示在每组前先列 $r$ 个 $x$；下标 $\{j_1,\ldots,j_w\}$ 表示按列出的零起始出口放入一组，其他有限出口取 $x$。$\neg\{j_1,\ldots\}$ 表示取所列出口的补集，$s:t$ 在出口集合中也含两端。无下标时从出口 $0$ 顺列，省去的末口无新增叶，其位置随该块的背景确定。 |
| $(T(\Box))\star V$，$\Sigma(V)$ | 前者将模板内的方框依次换为 $V$ 的每一项，输出整张新表；后者将表内各式由同一前缀相加。 |
| $x$，$x\langle T\rangle$，$x^{=}\langle T\rangle$ | 该位置引用此前的覆盖，不新增叶。$x\langle T\rangle$ 即乘积树文中的 $x(T)$，须在当前前缀盖住子形状 $T$。等号还要求沿用所引用子式的具体放置。$\operatorname{loc}(F,H)$ 将 $F$ 中尚未注明形状的 $x$ 统一绑定到环境 $H$。 |
| $D_h(F),S_h(F)$ | $D_h$ 将贡献部分的末项 $2^e$（含 $1=2^0$，$e<h$）改记为已盖的该形状；从深度至少 $h$ 开始的整段二进单位箭头保留。$S_h$ 将末项 $2^h$ 换为 $1$，将整段 $(2^{h+1})^\uparrow(1)$ 换为 $2$。两种操作都保留 $x$ 的注解。这里只用 $h=2,3$。 |

Nielsen 与 Owens 各节重新使用 $a_i$ 和表名。左边先给出一张表时，右边所列的项可以在同一节稍后定义。跨节引用标在右上方，例如 $a^{N_8}_{13}$ 是 Nielsen §4.8 的第十三项，$F^{O_{14}}$ 是 Owens §3.14 的输出。$N_j,O_j$ 的 $j$ 分别对应原论文 §4.$j$、§3.$j$。[乘积树及有序复制记号](<../abstract-covering-system-framework/README_CN.md>)

这里写全的是原构造的相对分支配方。$p_w$ 给出了确定路径；只写模数、要求重排或借用前序形状的地方，仍须同时满足所注明的背景。例如，一个部分箭头即使恰有三个新输入，也得说明它们分占哪三个出口。

<a id="m40"></a>

## Nielsen 的最小模数 40

<a id="n1"></a>

### §4.1　二进尾

删去模 $2,4,8,16,32$ 的五片叶。

$$
\begin{aligned}
F &=2_{11111}2^\uparrow
\end{aligned}
$$

<a id="n2"></a>

### §4.2　奇支上的三进开局

前一式保留删去 $6,12,18,24,36$ 后的深层叶，后一式在三进前缀 $202$ 内补一个出口。

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=3_{1}\cdot 2_{011}2^\uparrow +3_{21}\cdot 2_{01}2^\uparrow +3_{22}3^\uparrow (2_{0},2_{0}2^\uparrow ),\qquad F_{\mathrm{EXTRA}}=3_{202}3^\uparrow (1,0)
\end{aligned}
$$

<a id="n3"></a>

### §4.3　五叉填模八洞

目标为 $2_{110}$。末项沿 $5_{44}$ 进入更深的五叉，在其第 $3$ 口退出。

$$
\begin{aligned}
F &=5(2_{110},2_{110}2^\uparrow ,3(2_{11},3^\uparrow (2_{11},0),3^\uparrow (1,2_{1})),3^\uparrow (2_{110},2_{110}2^\uparrow ),\\
 &\quad 5^\uparrow (2_{1},2_{1}2^\uparrow ,3^\uparrow (1,2_{1}),3^\uparrow (2_{11},2_{11}2^\uparrow )))+5_{44}5^\uparrow (0,0,0,1)
\end{aligned}
$$

<a id="n4"></a>

### §4.4　七叉填模四洞

先在 $2_{10}$ 上作有限七叉，再把同一张六项表移到三个不同的七进前缀。模 $5$ 和模 $25$ 的地址也随支改变。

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

### §4.5　十一叉

把 $6,18$ 两洞合看，先填落在 $1+4\mathbb Z$ 的部分。首个输入是模 $4$ 类，因而输出模 $44$。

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

### §4.6　十三叉

转向 $3+4\mathbb Z$ 的另一半。先搬前十项，再把上一块的二进部分改写两次。

$$
\begin{aligned}
a_{11:12} &=[D_2(F^{N_{5}}),S_2(D_2(F^{N_{5}}))],\qquad F=13^\uparrow (a^{N_{5}}_{1:10},a_{11},a_{12})
\end{aligned}
$$

<a id="n7"></a>

### §4.7　十七叉

同时处理 $16,32$ 两洞。第十六项只填一部分。删去纯模 $17$ 和模 $34$ 时保留深层的 $289^\uparrow$。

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

### §4.8　十九叉

回到模 $12$ 洞。前十六项依次填入，最后一项是四个子式的并；首层留下的位置交给 §4.15。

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

### §4.9　二十三叉

填模 $24$ 洞。第十七项把两种三进尾放在不同的七进出口。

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

### §4.10　二十九叉

模 $4$ 洞内先取 $2+8\mathbb Z$。有序表的第一项 $1$ 只供复制；外层从第二项开始取。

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

### §4.11　三十一叉

改在 $6+8\mathbb Z$ 上重放前二十八项，再取两份改写后的二十九叉。

$$
\begin{aligned}
a_{29:30} &=[D_3(F^{N_{10}}),S_3(D_3(F^{N_{10}}))],\qquad F=31^\uparrow (a^{N_{10}}_{2:29},a_{29},a_{30})
\end{aligned}
$$

<a id="n12"></a>

### §4.12　三十七叉

填模 $36$ 洞中五叉箭头的第 $0,1,3$ 口。第 $2$ 口留给 §4.16，三十七叉自身的末两口留给 §4.17。第 24 项同时用到五进和十三进的部分覆盖。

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

### §4.13　四十一叉

处理 §4.7 删去模 $17$ 后的洞，留一个出口给 §4.22。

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

### §4.14　四十三叉

转到删去模 $34$ 后的洞。Nielsen 明写再填一份四十一叉，使四十三叉余两口，省去了四十一叉的逐口安排。本表以首口承接前序覆盖，把第 $2$ 至 $39$ 项在新位置重放，末口填 $1$。重放是因为换了模 $17$ 的类后，这些输入在新位置仍须覆盖。

$$
\begin{aligned}
A &=[A^{N_{13}},a_{40}],\qquad a_{40}=41^\uparrow (x,A^{N_{13}}_{2:39},1)\\
F &=43^\uparrow (A,0,0)
\end{aligned}
$$

<a id="n15"></a>

### §4.15　四十七叉

补完 §4.8 的十九叉。二十三叉在这个位置只须重填十八口。

$$
\begin{aligned}
A &=[1,2,a^{N_{8}}_{1:17},a_{20:46}],\qquad a_{20}=\Sigma((23^\uparrow c_{1})_{\neg\{0,4,5,9\}}[A_{1:18}])\\
a_{21:40} &=(19\cdot \Box)\star A_{1:20}\\
a_{41:46} &=[361^\uparrow (A_{1:18}),29^\uparrow (A_{1:28}),31^\uparrow (A_{1:30}),37^\uparrow (A_{1:36}),41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42})]\\
F &=47^\uparrow (A)
\end{aligned}
$$

<a id="n16"></a>

### §4.16　五十三叉

回到模 $36$ 洞，填 §4.12 留出的五进第 $2$ 口。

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

### §4.17　五十九叉

把 §4.12 的三十四项每两项分成一组，填三十七叉的末两口。五十九叉还留两口。

$$
\begin{aligned}
A &=[a^{N_{12}}_{1:35},a_{36:56}],\qquad a_{36:52}=(37^\uparrow c_{17})_{+34}[A_{1:34}]\\
a_{53:56} &=[41^\uparrow (A_{1:40}),43^\uparrow (A_{1:42}),47^\uparrow (A_{1:46}),53^\uparrow (A_{1:52})]\\
F &=59^\uparrow (A,0,0)
\end{aligned}
$$

<a id="n18"></a>

### §4.18　六十一叉

补 §4.14 的两口。四十项每两项复制一次，得到二十个新输入。

$$
\begin{aligned}
A &=[A^{N_{14}},a_{41:60}],\qquad a_{41:60}=(43^\uparrow c_{20})_{+40}[A^{N_{14}}]\\
F &=61^\uparrow (A)
\end{aligned}
$$

<a id="n19"></a>

### §4.19　六十七叉

补 §4.3 的模 $8$ 洞。有五份十七叉在同一组十一个出口取输入。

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

### §4.20　七十一、七十三、七十九、八十三

把 §4.4 在 $2+4\mathbb Z$ 中留下的两处再按模 $3$ 分为四处。四个外层分叉各取同一张表的一段。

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

### §4.21　八十九叉

接 §4.17 的两口。五十六项分成二十八对；外层使用前八十八项。

$$
\begin{aligned}
A &=[A^{N_{17}},a_{57:88}],\qquad a_{57:84}=(59^\uparrow c_{28})_{+56}[A^{N_{17}}]\\
a_{85:89} &=[61^\uparrow (A_{1:60}),67^\uparrow (A_{1:66}),71^\uparrow (A_{1:70}),73^\uparrow (A_{1:72}),79^\uparrow (A_{1:78})]\\
F &=89^\uparrow (A)
\end{aligned}
$$

<a id="n22"></a>

### §4.22　九十七叉与有限的一百零一叉

补 §4.13 的最后一口。两张表的前九十项取相同的子式，在各自的新地址上展开。Nielsen 明写九十项每六项一组，在九十七叉余下的六口上做出十五个候选输入。有限的 $101$ 只缺十一项。本表按组序取前十一项，这是在原文给出的余量中作的一次选择。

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

### §4.23　一百零三叉

补 §4.7 最后那个只填了一部分的输入。备选表有一百零八项，外层只取前一百零二项。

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

### 整树

$$
\begin{aligned}
E_{40} &=(F^{N_{1}})+(F^{N_{2}}_{\mathrm{MAIN}})+(F^{N_{2}}_{\mathrm{EXTRA}})+(F^{N_{3}})+(F^{N_{4}}_{\mathrm{INITIAL}})+(F^{N_{4}}_{49})+(F^{N_{5}})+(F^{N_{6}})+(F^{N_{7}})+(F^{N_{8}})\\
 &\quad +(F^{N_{9}})+(F^{N_{10}})+(F^{N_{11}})+(F^{N_{12}})+(F^{N_{13}})+(F^{N_{14}})+(F^{N_{15}})+(F^{N_{16}})+(F^{N_{17}})+(F^{N_{18}})+(F^{N_{19}})\\
 &\quad +(F^{N_{20}})+(F^{N_{21}})+(F^{N_{22}})+(F^{N_{23}})
\end{aligned}
$$

### Nielsen 数字简记的一组具体前缀

前面各表既可按原文的洞阅读，也可用下表将每个未定位的数字写成词。它给出逐块回读并用于全局覆盖验证的位置。表内 $a_n$ 表示普通因子 $n=p^e$ 所取的词，$b_n$ 表示箭头 $n^\uparrow$ 之前长 $e-1$ 的词，$t_n$ 表示该箭头只有一个输入时所用的出口。下表的 $a_n$ 只在本定位规则中使用。写成 $\langle 17\rangle$ 表示一个数码 $17$。

默认取 $a_{p^e}=(p-1)^{e-1}0$、$b_{p^e}=(p-1)^{e-1}$、$t_n=0$。记 $B(w)$ 为如下二进设置：把 $w$ 右补零至六位，对 $1\le e\le6$，$a_{2^e}$ 取前 $e$ 位，$b_{2^e}$ 取前 $e-1$ 位。另记 $T$ 为 $B(11110)$ 加上下列改动：

$$
a_{16}=b_{32}=1110,\quad a_3=b_9=1,\quad a_5=3,\quad
a_7=1,\quad b_{25}=0,\quad t_{3^e}=1 .
$$

| Nielsen §4 的节号 | 二进设置 | 其余改动（靠后的指定优先） |
|---|---|---|
| $1$–$4$ | 默认 | 使用式中已写出的词。 |
| $5,6$ | 依次 $B(00),B(01)$ | $a_3=0,\ a_9=b_{27}=20,\ a_{27}=b_{81}=200,\ t_{3^e}=1$。 |
| $7,13,14,18,22,23$ | $T$ | 取 $a_{17}=b_{289}=d$，其中 $14,18$ 取 $d=1$，其余取 $0$。取 $t_{289}=15$。第 $7$ 节改取 $b_{289}=\langle16\rangle,\ t_{289}=0$。第 $22$ 节加 $a_{41}=\langle39\rangle$。第 $23$ 节改取 $a_5=0,\ b_{49}=1$。 |
| $8,9,15$ | 第 $9$ 节 $B(010)$，其余 $B(00)$ | $a_3=b_9=1,\ a_{19}=b_{361}=\langle17\rangle$。第 $8$ 节改取 $b_{361}=\langle18\rangle,\ t_{361}=17$。 |
| $10,11$ | 依次 $B(100),B(101)$ | $a_7=b_{49}=0,\ t_{49}=5$。 |
| $12,16,17,21$ | $B(00)$ | $a_3=2,\ a_9=b_{27}=21$。 |
| $19$ | $B(110)$ | $a_3=b_9=1,\ a_5=b_{25}=2,\ t_{3^e}=1,\ t_{25}=3$。 |
| $20$ 的四个加项 | $B(10)$ | 依次取 $(d,f)=(0,1),(1,1),(2,1),(1,2)$。各项取 $a_3=b_9=d,\ a_5=b_{25}=f,\ a_7=b_{49}=5$。 |

先展开复制和 $D_h,S_h$，再按**调用所在的顶层块**定位。合数按各素数幂分开取词。已写明的分支保持原位，多输入箭头依式中次序，单输入箭头按 $t_n$ 把第 $0$ 口与第 $t_n$ 口交换。只收集实际新增的类时，跳过 $x$ 连同其形状注解。例如 §4.7 的第八输入中的 $64^\uparrow$ 由 $T$ 化成 $2_{11110}2^\uparrow$。这 $25$ 个顶层块逐块回读一致。按上述位置取并，C++ 已证明各坐标都无限次退出递归支的点全部被覆盖。[复算说明](../../verifier/README_CN.md#最小模数构造表)

<a id="m42"></a>

## Owens 的最小模数 42

以下 $E_{42}$ 重列工作区对 Owens 原配方的转录。节号、目标洞、原文明写的置换及跨节借用均按出处列出；原文省去的输入若由我们选定，则注明选法和理由。另有改变复制配方的 $E'_{42}$，在整树之后单列。原文按第一、第二、……个输入编号，本附录的出口下标从 $0$ 数。[Owens 原论文，第 2–3 章](https://scholarsarchive.byu.edu/etd/4329/)

<a id="o1"></a>

### §3.1　二进尾

固定在 $0+32\mathbb Z$ 中。这里的 $U$ 是供已盖整格引用的单位子形状。

$$
\begin{aligned}
F &=64^\uparrow,\qquad U=1
\end{aligned}
$$

<a id="o2"></a>

### §3.2　奇支上的三进开局

承接 Nielsen 的三进主体。额外的 $81^\uparrow$ 放在 $21+27\mathbb Z$ 内。

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=F^{N_{2}}_{\mathrm{MAIN}},\qquad F_{\mathrm{EXTRA}}=81^\uparrow (1,0)
\end{aligned}
$$

<a id="o3"></a>

### §3.3　五叉重排四洞

在偶支的 $4,8,16,32$ 洞上同时布置。$125^\uparrow$ 在 $5_{43}$ 内。下表用转录的三进出口次序，已盖形状写在 $x$ 旁。

$$
\begin{aligned}
F_{\mathrm{MAIN}} &=5(16+32,3(0,0,3^\uparrow (4+8,0)+3^\uparrow (16,32^\uparrow ))+64^\uparrow ,3(64^\uparrow ,4+8+16+32,3^\uparrow (1,2)),0,\\
 &\quad 5(2_{1},4+8+16+32,3^\uparrow (1,2),3^\uparrow (32^\uparrow ,4+8+16)+64^\uparrow ,5^\uparrow (1,2,3^\uparrow (1,2),4^\uparrow )))\\
F_{\mathrm{X}} &=4+8+16+64^\uparrow\\
F_{125} &=5(0,0,0,0,5(0,0,0,5^\uparrow (3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,4),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,8),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,16^\uparrow ),3^\uparrow (x\langle F_{\mathrm{X}}\rangle ,0)),0))
\end{aligned}
$$

<a id="o4"></a>

### §3.4　七叉

目标为 $8,16$ 洞。含 $9\cdot4$ 的项放在第三个七进出口；$125^\uparrow\cdot8^\uparrow$ 加在第五出口内的第四个五进分支。

**原文异读。** 印刷第 8 页末的第一项作 $125\cdot3^\uparrow\cdot4$，第 9 页汇总式中同一项作 $125^\uparrow\cdot3^\uparrow\cdot4$。下表采用第 9 页的整式，与紧接的 $8,16^\uparrow$ 两项一致。另列的固定分支变体在展开此项时，将外层五叉已经读入的一位计入 $125^\uparrow$ 所在的五进地址。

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

### §3.5　十一叉

用 Nielsen §4.5 的子式，使模 $11\cdot5$ 的类落在 $4+5\mathbb Z$，并在后续引用中保持同一改排。

$$
\begin{aligned}
F &=F^{N_{5}}
\end{aligned}
$$

<a id="o6"></a>

### §3.6　十三叉

用 Nielsen §4.6 的子式，使模 $13\cdot5$ 的类落在 $2+5\mathbb Z$。两块合填 $6,18$ 洞。

$$
\begin{aligned}
F &=F^{N_{6}}
\end{aligned}
$$

<a id="o7"></a>

### §3.7　十七叉

在 $12$ 洞使用 Nielsen §4.8 不含 $17$ 的十六项。第十三、十四项的已盖子形状随五进重排改变。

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

### §3.8　十九叉

在 $4$ 洞填五进首支。Owens 明写十一叉的第六口已经覆盖，并给出三个七叉中的第一个。下表保留旧转录，供后文 $44$ 对读。其 $a_{10}$ 将 $x$ 列在末口，$a_{19},a_{20}$ 又各只写了末口的新增项。这些位置出自旧转录。具体补写见。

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

### §3.9　二十三叉

补模 $24$ 洞。承接 Nielsen §4.9 时，将 $5^\uparrow(1,2,4,8)$ 重排为 $5^\uparrow(2,1,4,8)$。后面的引用使用同一置换。

$$
\begin{aligned}
F &=F^{N_{9}}
\end{aligned}
$$

<a id="o10"></a>

### §3.10　二十九叉

在 $4$ 洞的第二、第三个五进分支上，同时填它们的第一个三进出口。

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

### §3.11　三十一叉

模 $36$ 洞位于 $(1+4\mathbb Z)\cap(6+9\mathbb Z)$。原文 §3.11 段首明确给出这个交集，末段另作 $2\bmod4$；本表依段首，这也与 §3.4 预留的模 $36$ 位置一致。五叉中的一组按原文指定的 $(2,4,8^\uparrow,1)$ 排，以便 §3.16 借用。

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

### §3.12　三十七叉

在 $8$ 洞的第一个五进分支上填前两个三进出口。原文 §3.12 预告第三口交给 §3.16 的 $53$，实际 §3.16 处理 $4$ 洞，§3.17 明写用 $59$ 填这里的第三口。本表按实际施工的 §3.17 接续。[原文 §§3.12、3.16–3.17](https://scholarsarchive.byu.edu/etd/4329/)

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

### §3.13　四十一叉

在 $4$ 洞的第二个五进分支填第二个三进出口。逐项构造得到四十二个备选，去掉单位后取其中四十项。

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

### §3.14　四十三叉

在 $4$ 洞的第四个五进分支填中间的三进出口。第一项 $1$ 在外层给出纯模 $43$。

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

### §3.15　四十七叉

在同一五进分支改填第一个三进出口。前二十五项沿用 §3.14 的模式，三进条件随之移动。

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

### §3.16　五十三叉

填 $4$ 洞上的末个五进分支，只剩一个模 $25$ 的位置需要继续。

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

### §3.17　五十九叉

在 $8$ 洞的第一个五进分支上，补 §3.12 剩下的第三个三进出口。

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

### §3.18　六十一、六十七、八十九

在 $4$ 洞的第四个五进分支取第三个三进出口，再按模 $8$ 对分。$61$ 填一半，$67$ 填另一半，剩下一个 $67$ 出口交给 $89$。

Owens 指定先有 $63$ 项，再用 $61^\uparrow$ 加两项，使 $67^\uparrow$ 仅余一口；原文没有列出 $89^\uparrow$ 的 $88$ 个输入。下面将六十一叉分成两组各三十口，并给八十九叉取 $62+26$ 项，都是旧转录为补足省略所作的安排，绝对位置仍待核验。保留原文单口还可作如下条件性补写。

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

**按一口补写 $89$。** 设原文在后一半洞上的前 $63$ 项为 $A_1,\ldots,A_{63}$，各自盖住所需部分，合在一起叶模互异，均未用 $67,89$。假定另两项已按原文填好，给唯一余口编号 $65$，记 $L=67_{65}^{\uparrow}$。可取

$$
89^\uparrow(A_1,\ldots,A_{63},LA_1,\ldots,LA_{25}).
$$

在各轴无限次退出的点上，余点都在 $L$ 内，故在余点处 $LA_i$ 与 $A_i$ 等效。后 $25$ 项多了正的 $67$ 进深度，与前 $63$ 项的模分开，恰得 $88$ 个输入。其余顶层块均未用 $89$。此选法沿用 Owens 的 $63+2$ 步骤。两项 $61^\uparrow$ 能在同一组代表元上同时成立，仍是上游须核验的条件。

<a id="o19"></a>

### §3.19　七十一与七十三

在 $4$ 洞的第二个五进分支填最后一个三进出口。按模 $8$ 分成两半。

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

### §3.20　七十九与八十三

在 $32$ 洞的第四个五进分支，将三叉箭头的两个退出支分别交给 $79,83$。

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

### 整树

$$
\begin{aligned}
E_{42} &=F^{O_{1}}+F^{O_{2}}_{\mathrm{MAIN}}+F^{O_{2}}_{\mathrm{EXTRA}}+F^{O_{3}}_{\mathrm{MAIN}}+F^{O_{3}}_{125}+F^{O_{4}}_{\mathrm{MAIN}}+F^{O_{5}}+F^{O_{6}}+F^{O_{7}}+F^{O_{8}}+F^{O_{9}}+F^{O_{10}}+F^{O_{11}}+F^{O_{12}}\\
 &\quad +F^{O_{13}}+F^{O_{14}}+F^{O_{15}}+F^{O_{16}}+F^{O_{17}}+F^{O_{18}}_{61}+F^{O_{18}}_{89}+F^{O_{18}}_{67}+F^{O_{19}}_{71}+F^{O_{19}}_{73}+F^{O_{20}}_{79}+F^{O_{20}}_{83}
\end{aligned}
$$

**另行核验的变体 $E'_{42}$。** 它按同样二十节组织。§§3.2、3.3、3.19、3.20 各拆为两块，§3.18 拆为三块，共 $26$ 块。它改变了若干五进位置及后段复制配方，§3.18 将六十七叉的最后三口交给八十九叉。这 $26$ 块已通过全局几乎处处覆盖及模数互异核验。下文 $44$ 的替换引用表中的单口 $E_{42}$。

<a id="m44"></a>

## 毕嘉宸的最小模数 44

### 七叉的第三个输入

删去 Owens §3.4 的首层叶 $D=7_2\,3_0 2_1$。下式 $G_7$ 中的 $49^\uparrow$ 是 $7_6\,7^\uparrow$，在其第 $2$ 口用 $1$ 盖住旧输入的全部后代。以下各处 $i_j$ 都取这张共同的七进输入表。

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

### 模四十二的七个小修补

在 $7_2$ 内再走七叉。记 $L_j=7_2\,7_j^\uparrow$，$D_j=L_j\,3_0 2_1$，则 $D$ 几乎处处为 $D_0,\ldots,D_5$ 的不交并。下式 $r_1,\ldots,r_4$ 中的 $49^\uparrow$ 依次取 $L_0,\ldots,L_3$。在 $D_4$ 上，$r_{\mathrm{5A}},r_{\mathrm{5B}}$ 取 $L_4$，各盖一个模 $4$ 子类。在 $D_5$ 上，$r_6$ 取 $L_5$，盖模 $5$ 余 $4$ 的两半。

$$
\begin{aligned}
r_{1:4} &=[49^\uparrow \cdot 2,49^\uparrow \cdot 3,49^\uparrow \cdot (3\cdot 2),49^\uparrow \cdot 9^\uparrow (1,2)],\qquad r_{\mathrm{5A}}=49^\uparrow \cdot 4\\
r_{\mathrm{5B}} &=49^\uparrow \cdot (3\cdot 4),\qquad r_{6}=49^\uparrow \cdot 5
\end{aligned}
$$

### 六格共用的一百一十二项

在 $D_5$ 内，模 $5$ 余 $1,2,3$ 各分为两个模 $4$ 子类，三对分别配给 $(97,101),(103,107),(109,113)$。每次调用 $A$ 均取该格的二进、三进、五进祖先，$49^\uparrow\cdot\Box$ 取 $L_5$ 的单一出口。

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

### 八十九叉的八十八项

在 $D_5$ 内模 $5$ 余 $0$ 的两半，保留类已把余部限制在 $5_{43}$。表 $B$ 的 $25$ 取此前缀，$125^\uparrow$ 在此前缀内分叉，$49^\uparrow\cdot\Box$ 仍取 $L_5$。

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

### 替换模四十三的单位输入

四十一个保留项照原次序列出，以其中前四十项组成一个完整的四十一叉。把新项列在末口时，后续引用也作同一出口置换。

$$
\begin{aligned}
G_{43} &=43^\uparrow (a^{O_{14}}_{2:42},41^\uparrow (a^{O_{14}}_{2:41}))
\end{aligned}
$$

### 腾出八十九叉

在 Owens §3.18 的原位置换入 $127$。毕嘉宸的相对转录沿用原八十九叉的 $88$ 个输入，另列 $38$ 个已盖注记。

$$
\begin{aligned}
G_{127} &=127^\uparrow (a^{O_{18}}_{1:62},F^{O_{18}}_{\mathrm{59p},1:26},(x\langle U^{O_{1}}\rangle)^{[38]})
\end{aligned}
$$

若要把这 $38$ 个注记也换成给定子式，可取正文 §6 的改写。令 $V=a^{O_{18}}_{1:63}$，$L=67_{65}^\uparrow$ 是六十七叉余下的唯一出口。把 $G_{127}$ 换为下式，即得另一套输入：

$$
\widehat G_{127}=127^\uparrow\bigl(V,(L\cdot\Box)\star V\bigr).
$$

前 $63$ 项在 Owens 指定的半洞上使用，后 $63$ 项再加上 $L$ 的条件，两组都盖住所余部分。这一改写依赖 §3.18 的旧输入在该处成立。

### 模四十二的补类之并

将七个小修补、六个大素数分支和八十九叉一起从根加入。

$$
\begin{aligned}
R &=r_{1}+r_{2}+r_{3}+r_{4}+r_{\mathrm{5A}}+r_{\mathrm{5B}}+r_{6}+Q_{97}+Q_{101}+Q_{103}+Q_{107}+Q_{109}+Q_{113}+Q_{89}
\end{aligned}
$$

### 整树

$$
\begin{aligned}
E_{44} &=F^{O_{1}}+F^{O_{2}}_{\mathrm{MAIN}}+F^{O_{2}}_{\mathrm{EXTRA}}+F^{O_{3}}_{\mathrm{MAIN}}+F^{O_{3}}_{125}+G_{7}+R+F^{O_{5}}+F^{O_{6}}+F^{O_{7}}+F^{O_{8}}+F^{O_{9}}+F^{O_{10}}+F^{O_{11}}+F^{O_{12}}+F^{O_{13}}\\
 &\quad +G_{43}+F^{O_{15}}+F^{O_{16}}+F^{O_{17}}+F^{O_{18}}_{61}+G_{127}+F^{O_{18}}_{67}+F^{O_{19}}_{71}+F^{O_{19}}_{73}+F^{O_{20}}_{79}+F^{O_{20}}_{83}
\end{aligned}
$$

<a id="finite"></a>

## 从整树取出有限覆盖

分别对 $E_{40},E_{42},E_{44}$ 取未用素数 $q=107,97,131$。对一个尚未截断的 $p^\uparrow$，设进入时的 $p$ 进前缀为 $u$，此前所有收尾类的 $p$ 进深度至多为 $h$（初值 $0$）。保留前 $N$ 层，使剩余尾词 $v=u(p-1)^N$ 满足 $|v|\ge h+q$。沿指定最小模叶的路径时，另取 $N$ 大于该叶在这次箭头上经历的递归次数。设 $v|_i$ 为 $v$ 的前 $i$ 位，加入

$$
q_j\,p_{v|_{h+1+j}},\qquad 0\le j<q .
$$

每个尾点都由自己的 $q$ 进首位选中一类。这些类的模为 $q p^{h+1},\ldots,q p^{h+q}$。新轴 $q$ 保证它们与原叶模不同，深度递增保证同一 $p$ 的各次收尾互异。先截外层，再截保留的有限个内层，按箭头嵌套深度归纳即告完成。最小模 $40,42,44$ 的见证可分别取 $5\cdot8,\ 7\cdot3\cdot2,\ 11\cdot4$。在原构造的分支位置下，有限族的补集若非空便含正测度柱集，故几乎处处覆盖即给出整数上的处处覆盖。

在旧转录 $E_{42}$ 的 §3.7 中，第 $12,13,15$ 个十七叉出口（从 $0$ 数）共有九个 $x$ 的绝对位置待与前序分支联合核对。旧代表元检查点与当前转录的数码长度也不相容。毕嘉宸的十六格替换已有相对 $E_{42}$ 的位置核验，整树继承上述代表元问题。另给的 $E'_{42}$ 已在固定位置上通过全局核验，取 $q=97$ 即可有限化。[复算说明](../../verifier/README_CN.md#最小模数构造表)

从仓库根目录运行以下命令，可将本附录的递归式读回，比较每个具名子式、出口次序、$x$ 注解及根式。$E_{40},E_{42},E_{44}$ 的顶层块分别为 $25,26,27$ 个，均与相应转录逐块相同。命令使用 Python 与支持 C++23 的 G++。[回读程序](<../../verifier/checks/read_construction_tables.py>)

~~~sh
python covering-systems-papers/verifier/checks/read_construction_tables.py
~~~

原文和转录可逐节对读。[Nielsen §4](https://doi.org/10.1016/j.jnt.2008.09.016) · [Owens §3](https://scholarsarchive.byu.edu/etd/4329/) · [毕嘉宸原稿第 19 页](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=19>)
