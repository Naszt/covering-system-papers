# 附录　原来的三十八类构造

这个有限例子沿用封存原稿的三点证明。下表直接写出整数剩余类，模数按素数幂写出。各组按框架论文的素数轴排列。[框架论文](../abstract-covering-system-framework/README_CN.md) · [多重覆盖论文概览](README_CN.md) · [English](example-38-en.md)

## 1　三个见证点

三组类分别含 $0+2\mathbb Z$、$2+3\mathbb Z$、$0+5\mathbb Z$。第一、二组各盖住除少数剩余类以外的全部整数，且各自未盖的部分互不相交。第三组盖住这两处未盖的部分，同时保留 $0,2,5$ 的见证关系。

## 2　前两组留下哪些类

第一组在二进树上每次把留下的一支二分，依次取
$$
0+2\mathbb Z,\quad 3+2^2\mathbb Z,\quad 1+2^3\mathbb Z,\quad 13+2^4\mathbb Z.
$$
去掉偶数后留奇数，再依次留下 $1+2^2\mathbb Z,5+2^3\mathbb Z,5+2^4\mathbb Z$。所以第一组恰好留下 $5+2^4\mathbb Z$。

第二组沿三进树加深。先按模 $3$ 将整数分成三支。整支 $2+3\mathbb Z$ 收入第二组，在 $0+3\mathbb Z$ 内沿二进树取类，留下 $1+3\mathbb Z$ 继续三分。下一层将 $1+3\mathbb Z$ 分为 $7+3^2\mathbb Z,1+3^2\mathbb Z,4+3^2\mathbb Z$，依次作同样处理。沿主支继续下去，便得到表 1。第一、三列的全部条目组成第二组，末列是各行留下的部分。

| 整支收入第二组 | 在此支二分 | 二分时收入第二组 | 留下的类 |
|---|---|---|---|
| $2+3\mathbb Z$ | $0+3\mathbb Z$ | $3+2\cdot 3\mathbb Z,6+2^2\cdot 3\mathbb Z,12+2^3\cdot 3\mathbb Z,24+2^4\cdot 3\mathbb Z$ | $0+2^4\cdot 3\mathbb Z$ |
| $7+3^2\mathbb Z$ | $1+3^2\mathbb Z$ | $1+2\cdot 3^2\mathbb Z,10+2^2\cdot 3^2\mathbb Z,28+2^3\cdot 3^2\mathbb Z$ | $64+2^3\cdot 3^2\mathbb Z$ |
| $22+3^3\mathbb Z$ | $4+3^3\mathbb Z$ | $31+2\cdot 3^3\mathbb Z,58+2^2\cdot 3^3\mathbb Z$ | $4+2^2\cdot 3^3\mathbb Z$ |
| $67+3^4\mathbb Z$ | $13+3^4\mathbb Z$ | $13+2\cdot 3^4\mathbb Z$ | $94+2\cdot 3^4\mathbb Z$ |
| — | $40+3^4\mathbb Z$ | $121+2^2\cdot 3^4\mathbb Z$ | $40+2\cdot 3^4\mathbb Z,283+2^2\cdot 3^4\mathbb Z$ |

**表 1.** 四次三分后继续的支依次为 $1+3\mathbb Z,4+3^2\mathbb Z,13+3^3\mathbb Z,40+3^4\mathbb Z$。末行处理最后保留的一支。

例如在 $1+3^2\mathbb Z$ 中，先取奇数，再取模 $2^2$ 余 $2$ 的数，再取模 $2^3$ 余 $4$ 的数。只剩模 $2^3$ 余 $0$ 的数，与 $1+3^2\mathbb Z$ 相交即得 $64+2^3\cdot 3^2\mathbb Z$。表的前四行分别这样二分 $4,3,2,1$ 次。末行把 $40+3^4\mathbb Z$ 分成偶支 $40+2\cdot 3^4\mathbb Z$ 和奇支 $121+2\cdot 3^4\mathbb Z$，在奇支取 $121+2^2\cdot 3^4\mathbb Z$，余下 $283+2^2\cdot 3^4\mathbb Z$。这些分支穷尽整棵树，故末列的六个类恰为 第二组未盖的部分。

第一组留下的 $5+2^4\mathbb Z$ 全部模 $2^2$ 余 $1$。第二组留下的前五个类都由偶数组成，最后一个类模 $2^2$ 余 $3$。因此七个留下的类两两不交。每个整数已经被前两组中的至少一组盖住，七个类以外的每个整数同时落入两者。

## 3　沿模 5 的五个分支补齐

先看 第一组留下的 $5+2^4\mathbb Z$。在该类内按 $x\bmod 5$ 分为五份。余 $0$ 的一份用 $0+5\mathbb Z$ 就能盖住。余 $1$ 的一份保留奇偶条件，用 $1+2\cdot 5\mathbb Z$。余 $2$ 的一份再多保留一位，用 $17+2^2\cdot 5\mathbb Z$。五份依次用到 $5,2\cdot5,2^2\cdot5,2^3\cdot5,2^4\cdot5$ 五个不同的模。对其余六个类也这样做，并尽量沿用已经取过的整个剩余类。

| 待补的类 | $x\equiv0\bmod 5$ | $x\equiv1\bmod 5$ | $x\equiv2\bmod 5$ | $x\equiv3\bmod 5$ | $x\equiv4\bmod 5$ |
|---|---|---|---|---|---|
| $5+2^4\mathbb Z$ | $0+5\mathbb Z$ | $1+2\cdot 5\mathbb Z$ | $17+2^2\cdot 5\mathbb Z$ | $13+2^3\cdot 5\mathbb Z$ | $69+2^4\cdot 5\mathbb Z$ |
| $0+2^4\cdot 3\mathbb Z$ | $0+5\mathbb Z$ | $6+2\cdot 3\cdot 5\mathbb Z$ | $12+2^2\cdot 3\cdot 5\mathbb Z$ | $48+2^3\cdot 3\cdot 5\mathbb Z$ | $144+2^4\cdot 3\cdot 5\mathbb Z$ |
| $64+2^3\cdot 3^2\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $82+2\cdot 3^2\cdot 5\mathbb Z$ | $28+2^2\cdot 3^2\cdot 5\mathbb Z$ | $64+2^3\cdot 3^2\cdot 5\mathbb Z$ |
| $4+2^2\cdot 3^3\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $58+2\cdot 3^3\cdot 5\mathbb Z$ | $4+2^2\cdot 3^3\cdot 5\mathbb Z$ |
| $94+2\cdot 3^4\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $13+3^3\cdot 5\mathbb Z$ | $94+2\cdot 3^4\cdot 5\mathbb Z$ |
| $40+2\cdot 3^4\mathbb Z$ 或 $283+2^2\cdot 3^4\mathbb Z$ | $0+5\mathbb Z$ | $1+3\cdot 5\mathbb Z$ | $22+3^2\cdot 5\mathbb Z$ | $13+3^3\cdot 5\mathbb Z$ | $364+3^4\cdot 5\mathbb Z$ |

**表 2.** 每行从左到右取五个补类。表中同一个类只取一次。末行的两个待补类均包含于 $40+3^4\mathbb Z$，因而可以共用整行。

表 2 的包含关系可以逐格检验。设行首为 $h+n\mathbb Z$，第 $j$ 列的补类为 $a+5d\mathbb Z$，其中 $0\le j<5$，$5\nmid d$。各格的数字满足
$$
d\mid n,\qquad a\equiv h\pmod d,\qquad a\equiv j\pmod 5 .
$$
若 $x\in h+n\mathbb Z$ 且 $x\equiv j\pmod5$，则 $x\equiv a\pmod d$，从而 $x\equiv a\pmod{5d}$。例如末行末格只需保留模 $3^4$ 余 $40$ 与模 $5$ 余 $4$ 这两个条件。两者合起来正是 $364+3^4\cdot 5\mathbb Z$。由此每个待补类的五份都被盖住。

逐列合并表 2 的重复条目，五列分别给出 $1,3,4,5,6$ 个不同的模，各列之间也没有重模，故第三组有 $19$ 个类。第一组只用 $2$ 的幂，第二组的每个模含 $3$ 而不含 $5$，第三组的每个模含 $5$。由此共有 $4+15+19=38$ 个模数互异的类。

第三组盖住前两组各自留下的部分。因为这两处互不相交，每个整数至少属于两组。三个见证点的全部覆盖类可从两张表读出。

| 整数 | 恰好覆盖该整数的两个类 |
|---|---|
| $0$ | $0+2\mathbb Z$，$0+5\mathbb Z$ |
| $2$ | $0+2\mathbb Z$，$2+3\mathbb Z$ |
| $5$ | $2+3\mathbb Z$，$0+5\mathbb Z$ |

三个类两两须异色，故此例不可分解。$\square$

## 4　一个周期内的覆盖重数

有些整数必然被覆盖两次以上。一般地，一个非空有限类族若模数两两不同且均大于 $1$，它的覆盖重数就不能处处相同。设 $M$ 是最大模，$L$ 为各模的最小公倍数，$\zeta$ 是本原 $M$ 次单位根。若重数 $w(x)$ 为常数，则 $\sum_{x=0}^{L-1}w(x)\zeta^x=0$。另一方面，对每个类 $a+m\mathbb Z$ 分别求和，公比为 $\zeta^m$ 的等比和在 $m<M$ 时为零。唯一的模 $M$ 类贡献 $(L/M)\zeta^a\ne0$，产生矛盾。

本例的周期长为 $2^4\cdot3^4\cdot5=6480$。在一个周期内逐点计数，得到

| $r$ | $2$ | $3$ | $4$ |
|---|---:|---:|---:|
| 满足 $w(x)=r$ 的 $0\le x<L$ 的个数 | $3759$ | $2506$ | $215$ |

每个类都包含一个恰被覆盖两次的整数。例如 $4$ 恰由 $0+2\mathbb Z$ 和 $4+2^2\cdot 3^3\cdot 5\mathbb Z$ 覆盖，删去其中任一类，$4$ 就只剩一重覆盖。因此这组 $38$ 个类中的每一个都不可删。这个极小性结论只针对本例。下列命令从本文目录运行，直接读取第一组及两张表，核对补集、五进各格的包含关系、三个见证点和完整周期内的重数。[复核程序](verify.py)

~~~sh
python verify.py
~~~

## 文献与构造来源

1. Š. Porubský. On $m$ times covering systems of congruences. *Acta Arithmetica* **29** (1976), 159–169. [期刊论文](https://doi.org/10.4064/aa-29-2-159-169)
2. H. Pan and L.-L. Zhao. Clique numbers of graphs and irreducible exact $m$-covers of the integers. *Advances in Applied Mathematics* **43** (2009), 24–30. [期刊论文](https://doi.org/10.1016/j.aam.2008.09.004) · [作者预印本，定理 1.3](https://arxiv.org/abs/0804.0901)
3. 这 $38$ 个类与三个见证点见 2026 年 9 月 6 日封存的《覆盖系统》。第 29 页给出手绘树及类表，第 30 页给出不可分解性与补类证明。表 1、表 2 将同一构造按三进、五进分支重排。关于逐类不可删的周期核对为本次整理所加。[第 29 页](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=29>) · [第 30 页](<../../2026-09-06/覆盖系统-26-9-6.pdf#page=30>)
