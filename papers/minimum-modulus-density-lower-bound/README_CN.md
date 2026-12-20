# 指定最小模数的整数覆盖系统的密度下界

[English](README.md) | 简体中文

Chunyin Zhao · [doi:10.5281/zenodo.25453156](https://doi.org/10.5281/zenodo.25453156)

[英文全文](minimum-modulus-density-lower-bound.pdf) · [中文全文](minimum-modulus-density-lower-bound.pdf#page=17) · [TeX 源码](minimum-modulus-density-lower-bound.tex)

在本目录用 XeLaTeX 连续编译两次即可生成中英合订版。

设 $\mathcal C$ 是整数上的有限覆盖，模数两两不同。记 $\rho(k)$ 为最小模数恰为 $k$ 时，模数倒数和 $\sum_i1/m_i$ 的下确界。允许任意次素数幂。

**定理 1。** 对下列八个 $k$，有 $\rho(k)>b_k$。

$$
\begin{array}{c|cccc}
k&5&8&9&10\\ \hline
b_k&1.01270163&1.00563089&1.00563258&1.00620846\\[3pt]
k&12&14&15&16\\ \hline
b_k&1.00743371&1.01672795&1.01673709&1.01681829
\end{array}
$$

[最小模数为 6 的下界](../minimum-modulus-6-density-lower-bound/README_CN.md)对所有最小模数至少为 $5$ 的覆盖给出统一估计。这里进一步利用最小模数对应的剩余类，估计只用素数 $2,3,5,7$ 时的重复覆盖量和未覆盖密度。对其余剩余类，我们按投影所占的比例扣除重复贡献。

**定理 2。** 令 $\mathcal K=\{5,6,8,9,10,12,14,15,16\}$。则

$$
\begin{aligned}
\inf_{\substack{k\ge5\\ k\notin\mathcal K}}\rho(k)&\ge1.030933078776>\rho(6),\\
\min_{k\ge5}\rho(k)&=\min_{k\in\mathcal K}\rho(k)>1.00250048.
\end{aligned}
$$

对 $k\ge19$，我们有统一下界 $1.03157758$。当 $k=18$ 时，七光滑部分的极值估计不足以完成比较。我们先强制模 $20,24,30,36$ 的类出现，再按模 $30$ 的类所在的奇偶支分别排除最后两种情形。

**定理 3。** 若最小模数为素数，则有

$$
\inf_{\substack{p\ge7\\p\ \mathrm{prime}}}\rho(p)>1.04433809,\qquad
\inf_{\substack{p\ge11\\p\ \mathrm{prime}}}\rho(p)>1.06618654.
$$

模七的类直接限制七光滑部分的投影。对 $11\le p\le79$，将模 $p$ 的类与其余模数为 $bp$、$b$ 七光滑的类合并估计。对 $p\ge83$，只用七光滑容量已足够。第二个界改进了 [Filaseta、Kalogirou 与 Klein 的定理 2](https://arxiv.org/abs/2610.34541v2) 在素数 $p\ge11$ 时给出的 $1+10^{-33}$。

结合[最小模数为 6 的构造](../minimum-modulus-6-density/README_CN.md)，我们猜想

$$
\rho(6)=\min_{k\ge5}\rho(k).
$$

[核验程序](../../verifier/checks/verify_small_moduli.py)需要 Python、NumPy 和 SciPy。在仓库根目录运行以下命令。第一条核验表中八个界，采用已给定的尾项上界。第二条还重算至 $10^8$ 的分段和及其后的无穷尾上界。

~~~sh
python -B verifier/checks/verify_small_moduli.py
python -B verifier/checks/verify_small_moduli.py --full
~~~

[素数最小模核验程序](../../verifier/checks/verify_prime_minima.py)使用已核验的十一组和十四组尾项界。

~~~sh
python -B verifier/checks/verify_prime_minima.py
~~~

## 最小模十八的计算核验

[统一核验程序](../../verifier/checks/minimum_modulus_18/verify.py)按证明中的分支调用各项计算。在仓库根目录运行，须保留 Python 断言。

- **audit** 检查模六位置的分类、常数之间的不等式及各程序入口。该模式不重算容量和投影。
- **end** 复算 $41$ 至 $131$ 的费用和最后两支，使用已给出的尾项界。
- **all** 逐组运行数值检验，包括前段容量、位置、投影及完整尾项。任一程序失败即停止。

各项检验使用指定的分支假设。论文给出归约的数学依据，程序核验相应的不等式。

~~~sh
python -B verifier/checks/minimum_modulus_18/verify.py audit
python -B verifier/checks/minimum_modulus_18/verify.py end
python -B verifier/checks/minimum_modulus_18/verify.py all
~~~

最小模六的有限构造和统一下界分别使用以下程序。

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_all.py
python -B verifier/checks/verify_density_lower_bound.py
~~~

[返回整数环结果](../../README_CN.md#整数环结果)
