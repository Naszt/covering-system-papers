# 最小模数为 6 的覆盖系统的密度下界

[English](README.md) | 简体中文

Chunyin Zhao · [doi:10.5281/zenodo.25142662](https://doi.org/10.5281/zenodo.25142662)

[英文全文](minimum-modulus-6-density-lower-bound.pdf) · [中文全文](minimum-modulus-6-density-lower-bound.pdf#page=12) · [TeX 源码](minimum-modulus-6-density-lower-bound.tex)

在本目录用 XeLaTeX 连续编译两次即可生成中英合订版。

这一下界于 2026 年 12 月 13 日得到，属于封存后的工作。

记 $\rho(6)$ 为最小模数恰为 $6$ 的有限模互异整数覆盖的模数倒数和的下确界。我们证明 $\rho(6)>1.00250048$。同一估计适用于最小模数至少为 $5$ 的所有这类覆盖。

设 $\mathcal C$ 为有限模互异整数覆盖，模数允许含任意次素数幂。记 $R=\sum_i1/m_i-1$。只保留模数形如 $2^a3^b$ 的剩余类，记未覆盖部分的密度为 $\Delta$，这些类的倒数和减去并集密度为 $R_3$。

**定理。** $12.488195(R-R_3)>\Delta/8-0.00002349$。

最小模数至少为 $5$ 时，纯二幂与纯三幂对应的两族剩余类给出 $\Delta\ge1/4-3R_3$。结合[最小模数为 6 的构造](../minimum-modulus-6-density/README_CN.md)，得到

$$
1.00250048<1+\frac{1/32-0.00002349}{12.488195}
\le \rho(6)<1.030933078776.
$$

[核验程序](../../verifier/checks/verify_density_lower_bound.py)只用 Python 标准库。从仓库根目录运行以下命令。程序用整数及有理数核验重抽样参数、分段求和与无穷尾上界。

~~~sh
python -B verifier/checks/verify_density_lower_bound.py
~~~

[返回整数环结果](../../README_CN.md#整数环结果)
