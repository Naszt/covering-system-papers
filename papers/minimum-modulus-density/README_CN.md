# 指定最小模数的整数覆盖系统的密度上界

[English](README.md) | 简体中文

Chunyin Zhao, Jiachen Bi · [doi:10.5281/zenodo.25503315](https://doi.org/10.5281/zenodo.25503315)

[英文全文](minimum-modulus-density.pdf) · [中文全文](minimum-modulus-density.pdf#page=8) · [TeX 源码](minimum-modulus-density.tex)

在本目录用 XeLaTeX 连续编译两次即可生成中英合订版。

设 $\mathcal C=\{a_i+m_i\mathbb Z:1\le i\le n\}$ 覆盖 $\mathbb Z$，其中 $1<m_1<\cdots<m_n$。记

$$
\rho(\mathcal C)=\sum_{i=1}^n\frac1{m_i},\qquad
\rho(k)=\inf_{m_1=k}\rho(\mathcal C).
$$

对下表中的每一个 $k$ 和任意 $\varepsilon>0$，存在 $m_1=k$ 的有限模互异覆盖，使 $\rho(\mathcal C)<C_k+\varepsilon$。因此 $\rho(k)\le C_k$。

$$
\begin{array}{c|r|c|r}
k&C_k&k&C_k\\ \hline
5&\frac{2765136169}{2483712000}&12&\frac{61}{48}\\
8&\frac{9}{8}&14&\frac{4898951708819713}{1960304467968000}\\
9&\frac{551}{432}&15&\frac{231424576509661}{93347831808000}\\
10&\frac{59}{48}&16&\frac{222845902783307}{85880005263360}
\end{array}
$$

模五的构造从 $9/8$ 出发，先用七叉树替换一个只需覆盖偶数的剩余类，再缩小其中四处重叠。模八的构造用 $39$ 个路径族得到 $9/8$。全部构造覆盖 $5\le k\le48$，其中模六另见[更强的专篇结果](../minimum-modulus-6-density/README_CN.md)。相同八个参数的[下界](../minimum-modulus-density-lower-bound/README_CN.md)可供对照。

对 $40\le k\le48$，有 $\rho(k)<U_k$。取模 $42,44,45,48$ 的四份固定构造。其余五项由最小模数更大的构造添入 $0+k\mathbb Z$ 得到，费用增加 $1/k$。

$$
\begin{array}{c|r|c|r|c|r}
k&U_k&k&U_k&k&U_k\\ \hline
40&3.7409229181&43&4.2064854084&46&6.4663564080\\
41&3.7403131620&44&4.1832295945&47&6.4658938733\\
42&3.7159229181&45&5.8778650648&48&6.4446172775
\end{array}
$$

## 复核

从仓库根目录运行以下命令。使用 MinGW-w64 时，在两条编译命令末尾各加上 -lshell32，所有可执行文件名均加上 .exe。

~~~sh
g++ -std=c++23 -O2 -pthread verifier/checks/minimum_modulus_density/verify_fixed_cover.cpp -o verify_fixed_cover
g++ -std=c++23 -O2 -pthread verifier/checks/minimum_modulus_density/verify_bi45.cpp -o verify_bi45
python -B verifier/checks/minimum_modulus_density/verify.py ./verify_fixed_cover ./verify_bi45
python -B verifier/lean48/verify.py
~~~

[核验目录](../../verifier/checks/minimum_modulus_density/)中的第一条 Python 命令复算 $44$ 个最小模数及其精确费用，并调用两个 C++ 程序检查 $38$ 份递归式的覆盖性和模数互异性。模 $45$ 用压缩的指数集合检查互异性，无需展开全部路径族。每行依次输出 $k$、路径族数和 $\lfloor 10^{10}C_k\rfloor+1$。省略两个可执行文件参数可单独复算数值。

第二条 Python 命令按[模 48 专篇](../minimum-modulus-48/README_CN.md)的说明用 Lean 4.33.1 重放覆盖性与互异性证明。费用计算直接读取同一份[节点表](../../verifier/lean48/tree.dat)。
