# 二元多项式环的最小模次数八

[最终定理](BinaryCover.lean) `BinaryCover.minimum_degree_eight` 形式化了《有限域上具有大最小模次数的覆盖系统》§5.3 的存在性命题。它是在封存稿次数七构造基础上完成的后续证明。

令 $R=\mathbb F_2[x]$。存在有限集 $S\subset R$ 和函数 $a:R\to R$，满足

$$
\begin{aligned}
&\forall m\in S,\quad m\text{ monic},\qquad \deg m\ge8,\\
&\exists m\in S,\quad \deg m=8,\\
&\forall m\in S,\quad p\mid m,\quad p\text{ irreducible}\ \Longrightarrow\ \deg p\le9,\\
&\forall f\in R,\quad \exists m\in S,\quad m\mid f-a(m).
\end{aligned}
$$

每个模只有一个代表元。模本身组成 Lean 的 `Finset (Polynomial (ZMod 2))`，故模互异。允许任意幂。定理逐点覆盖整个环，包括永不离开递归分支的点。§5.4 中恰有 $103$ 个八次模的加强结论另需计数和换项证明。

## 复算

在本目录使用 Lean 和 Mathlib v4.33.1。已提供 `lean-toolchain`、`lake-manifest.json` 和三份证书。首次执行需下载依赖。以下命令只取用到的 Mathlib 模块及其依赖。

~~~sh
lake exe cache get Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.Polynomial.FieldDivision Mathlib.Algebra.Field.ZMod Mathlib.RingTheory.Coprime.Lemmas Mathlib.Data.Fintype.Pi Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Associated Mathlib.Algebra.Polynomial.RingDivision
lake build BinaryCover
~~~

如要在更换证书后强制重新读取，运行 `lake env lean ./Replay.lean`。最终文件末尾的 `#print axioms` 列出 `propext`、`Classical.choice`、`Quot.sound` 以及五处 `native_decide` 求值，对应 `deg`、`pair`、`positive`、`price_le` 和 `replay`。这些计算信任 Lean 原生求值链。证明没有手写公理、`sorry` 或来自外部验证器的真假假设。

可选的 Python 复算使用标准库。在本目录运行

~~~sh
python -B ../checks/verify_f2_degree_eight.py
python -B generate.py
~~~

第一条复查[原始配方](../examples/f2_degree_eight.json)。第二条从配方再生成三份数据并比较内容，忽略系统换行差异。正常输出为 `108920 212273 212272`。只有显式加 `--write` 才会覆盖数据。Lean 直接核验证书，构建时无需 Python。

## 从数码到剩余类

[Axes](Axes.lean) 逐项给出 $127$ 个首一多项式的系数，低位在前，最高项的 $1$ 省略。各次数的个数为

$$
\begin{array}{c|rrrrrrrrr}
e &1&2&3&4&5&6&7&8&9\\ \hline
n_e&2&1&2&3&6&9&18&30&56
\end{array}
$$

先证明列表异或与移位分别实现多项式加法与乘以 $x$ 的幂，再证明可执行的消元检查推出两两互素。证明只需要这些多项式首一、次数正确、两两互素。由乘积的不可约因子必整除某一个底数，得到次数至多九。

[Bridge](Bridge.lean) 以反复带余除法取数码。次数 $e$ 的轴将余式的前 $e$ 个系数一一编码为 $0,\ldots,2^e-1$。两个多项式前 $d_i$ 位相同，其差就被 $P_i^{d_i}$ 整除。用两两互素合并，得

$$
M(d)=\prod_i P_i^{d_i},\qquad \deg M(d)=\sum_i d_i\deg P_i.
$$

反过来 $M(d)\mid M(d')$ 推出 $d_i\le d'_i$。由此，相同模对应的指数向量相同。只要对每个输入选出的向量有统一上界，且同一向量的输入在相应前缀上一致，就可以在每个非空原像中选出一个代表元。最后把 $x^8$ 并入模集合以显式给出等号见证。若它已出现，集合插入保留原来的代表元。

## 有限决策证书

[Close](Close.lean) 在五根低轴上分别保留 $8,8,4,3,3$ 位，其他轴保留零位。再多读一位时，将保留位置之后首次不等于 $2^e-1$ 的数码移到此处。处理长尾的办法见下节。

[Low](Low.lean) 对每个分叉检查全部可能数码。沿途记录的是轴编号、从零开始的位置和数码。到达一行时，必须能从记录读出该行所要求的每一个前缀。三份文件都从零编号。

- [rows.dat](rows.dat) 的 $108920$ 行给出只用编号 $0$ 至 $13$ 的轴的前缀。空格分开各轴，冒号分开轴号和数码。实际使用的每行须通过次数下界、深度上界和按十四维指数向量反查原行号的检验。反查使用完整向量作键。
- [plans.dat](plans.dat) 按外层轴号存储生成输入的次序，行内从右向左处理。只有轴号的项表示自由轴。编号 $40$ 没有用作外层。七次轴用作外层的有 $17$ 个，另一个仍可在高次层内部使用。
- [tree.dat](tree.dat) 的 $212273$ 个节点以末行 $212272$ 为根。首项为 $0$ 时引用低层行，首项为 $1$ 时引用外层方案。首项为 $i+2$ 时按第 $i$ 轴的指定位置分叉，第二项为位置，其余项按数码列出子节点。检查器最多递归 $40$ 层，耗尽预算即失败。

[Bank](Bank.lean) 和 [Terminal](Terminal.lean) 同时证明输入存在性和模互异性。原列有 $n$ 项，新轴已指定 $l$ 位，令 $r=2^e-1$。祖先输入编号为 $na+k$，其中 $0\le a\le l,\ 0\le k<n$。完整组的编号为 $n(l+1)+u$，若退出数码为 $b$，就取旧输入 $ru+b$。新轴的深度区分祖先和完整组。旧指数向量确定旧编号，再用商和余数还原组号和退出数码。因此每步可得

$$
n(l+1)+\lfloor n/r\rfloor
$$

份输入。另记录可能具有次数零或一的编号，放入六次和七次外层前逐个避开。五次层在二叉轴之后优先取展开行数较少的子树，六次以上的输入按上述编号选择。与原稿的按最低次数排序有差异。

[Sound](Sound.lean) 合并两部分。高层所有输入的最大轴号恰为外层号，内部没有九次轴。低层的最大轴号小于 $14$。同一外层的任何两次命中都由同一份方案处理。[Replay](Replay.lean) 对整棵树运行已证明正确的检查器。

## 有限收尾

设 $c_i$ 是保留位数。若各轴在位置 $c_i$ 至统一上界 $N-1$ 内都能退出，把用到最后一位的深度换回实际退出深度加一，其余深度不动。取与 $c_i+1$ 的较小者即可还原压缩深度。被跳过的数码全是继续数码，故前缀一致性随之恢复。

[Finish](Finish.lean) 处理另一种情况。把所有轴前九位构成的有限集编号为 $0,\ldots,L-1$，取 $N=10+L$。若某轴 $i$ 在指定区间一直不退出，取该轴指数为 $10$ 加上输入的编号，并将编号 $125,126$ 两轴中异于 $i$ 的轴各取一次。其余指数为零。这样每个补模都同时含有最后两根九次轴，主体至多含其中一根。唯一的大指数标出长尾所在轴及初始数码，后续所需数码均已知。即使长尾轴本身是最后两轴之一，仍可区分。

这个统一上界为简化形式化而取，比按射线单独分配的上界宽。证明只断言有限性，不给出原稿方案的类数。
