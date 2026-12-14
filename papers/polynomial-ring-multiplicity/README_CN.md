# 有限域上多项式环的覆盖重数

[English](README.md) | 简体中文

Chunyin Zhao · [doi:10.5281/zenodo.25176611](https://doi.org/10.5281/zenodo.25176611)

[英文全文](polynomial-ring-multiplicity.pdf) · [中文全文](polynomial-ring-multiplicity.pdf#page=14) · [TeX 源码](polynomial-ring-multiplicity.tex)

在本目录用 XeLaTeX 连续编译两次即可生成中英合订版。

在 $\mathbb F_q[x]$ 上，取有限个剩余类，模为两两不同的首一非常数多项式。记 $r_q$ 为这类剩余类族所能达到的最大逐点覆盖重数。

$$
\begin{array}{c|rrrrrr}
q&2&3&4&5&7&8\\ \hline
\mathrm{Lower}&6&3&2&1&0&0\\
\mathrm{Upper}&11&5&3&2&1&1
\end{array}
$$

当 $q=7,8$ 时，一重覆盖是否存在仍未确定。

允许模数有相同次数，也允许不可约因子取任意幂。逐点多重覆盖不要求能拆成若干个覆盖。若允许单位模出现一次，$r_q$ 恰增加一。

四个构造都留有未用模，由[框架的自收尾定理及其保持覆盖重数的推论](../abstract-covering-system-framework/README_CN.md)，只用原坐标即可得到有限多重覆盖。

另加一根轴同时收尾时，二、三、四元域的构造分别用 $102884241$、$436237359$、$52017532$ 个剩余类。五元域沿用同一收尾方法得到 $96362$ 类的一重覆盖。更小的 $17194$ 类构造见[多项式环上的构造](../polynomial-ring-constructions/README_CN.md)。

逐轴扭曲给出二、三、四、七、八元域的上界。对五元域，若存在三重覆盖，则只含一次因子的模数所迫使的重叠给出下界 $3.0308171875$，而同一比较量的上界为 $3.030792$。

## 复算

从仓库根目录运行以下命令，依次核验有限构造、逐轴期望上界和五元域的三重排除。使用 Python 3.10 或以上版本，第三条还需支持有符号 128 位整数的 C++17 编译器 g++。

~~~sh
python -B verifier/checks/polynomial_multiplicity/fq_multicover.py
python -B verifier/checks/polynomial_multiplicity/verify_pointwise_multiplicity.py
python -B verifier/checks/polynomial_multiplicity/verify_f5_three_exclusion.py
~~~

[返回整环结果](../../README_CN.md#整环结果)
