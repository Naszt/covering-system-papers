# 整数覆盖系统中模数的最小间隔

[English](README.md) | 简体中文

Chunyin Zhao · [doi:10.5281/zenodo.25118010](https://doi.org/10.5281/zenodo.25118010)

[英文全文](minimum-modulus-gap.pdf) · [中文全文](minimum-modulus-gap.pdf#page=10) · [TeX 源码](minimum-modulus-gap.tex)

模数间隔问题及这两个界均为 2026 年 9 月 6 日封存后的工作。

设 $\mathcal C$ 是由 $a_i+n_i\mathbb Z$ 组成的有限整数覆盖，$1<n_1<\cdots<n_k$。记

$$
\Delta(\mathcal C)=\min_{1\le i<k}(n_{i+1}-n_i),\qquad
G_{\mathbb Z}=\max_{\mathcal C}\Delta(\mathcal C).
$$

**定理。** $6\le G_{\mathbb Z}\le36$。模数允许含任意高次素数幂。

## 间隔六的两个构造

把四重覆盖中除 $1$ 以外的三重分别放入三叉树的三个分支，再套一层二叉。

$$
\begin{aligned}
2\Bigl(1,\,3\Bigl(&2^\uparrow,\,3^\uparrow,\\
&5^\uparrow(1,2^\uparrow,3^\uparrow,0)\\
&{}+7^\uparrow(1,2^\uparrow,3^\uparrow,5_3^\uparrow,
5_3^\uparrow2^\uparrow,5_3^\uparrow3^\uparrow)
\Bigr)\Bigr).
\end{aligned}
$$

三支分别引入 $11,13,17$ 收尾，保留内部的模 $2,3$ 类。记 $m$ 遍历三个有限覆盖的内部模数。所得模数为 $2$ 和 $6m$，其中 $12,18$ 相差六。

将三叉分支改为两层二叉，另加一个直接盖住的分支。

$$
\begin{aligned}
2\Bigl(1,\,2\Bigl(&2(1,2^\uparrow),\\
&2\Bigl(3^\uparrow,\,5^\uparrow(1,2^\uparrow,3^\uparrow,0)\\
&\qquad{}+7^\uparrow(1,2^\uparrow,3^\uparrow,5_3^\uparrow,
5_3^\uparrow2^\uparrow,5_3^\uparrow3^\uparrow)
\Bigr)\Bigr)\Bigr).
\end{aligned}
$$

此时模数为 $2,8$ 和 $8m$。只有 $2,8$ 相差六，其余任意两个模数至少相差八。调整前几项以达到间隔七仍有困难。

## 最小间隔的上界

反设相邻模数之差均至少为 $37$。先按是否出现模 $2$ 分情形。若出现，则平移使该类覆盖奇数，在偶数上取 $x=2y$。令 $r$ 为其余各类中与偶数相交者的最小原模数。投影后的周期为 $n/\gcd(n,2)$，间隔限制始终施加在原模数上。

对小素数构成的模数，按间隔限制递推最大权重。其余模数按最大素因子分层，用扭曲测度估计。含模 $2$ 时，配对互补约数，再扣除与首个有效类的交叠。计入全部幂次和无穷尾后，四种情形下覆盖部分的概率上界如下。

$$
\begin{array}{ll|r}
2 & \text{Case} & \text{Upper bound}\\ \hline
\text{Absent} & 3\ \text{absent} & 0.930425819434\\
\text{Absent} & 3\ \text{present} & 0.995590586965\\
\text{Present} & r=40 & 0.998505478286\\
\text{Present} & r\ne40 & 0.990649450104
\end{array}
$$

每个上界都严格小于一，与覆盖矛盾。间隔 $36$ 的可达性仍未确定。

[间隔上界核验程序](../../verifier/checks/verify_gap37.py)

在本目录用 XeLaTeX 连续编译两次 `minimum-modulus-gap.tex`。从仓库根目录运行以下命令，需安装 Python、NumPy 和 Numba。默认使用已保存的分段合计及大素数层上界。加上 `--recompute` 可从头复算全部分段、配对扣量和大素数层，详见附录 A。

~~~text
python -B verifier/checks/verify_gap37.py
~~~

[返回整数环结果](../../README_CN.md#整数环结果)
