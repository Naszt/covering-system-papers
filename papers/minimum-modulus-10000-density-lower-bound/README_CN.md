# 最小模数至少为一万的整数覆盖系统的密度下界

[English](README.md) | 简体中文

Chunyin Zhao · [doi:10.5281/zenodo.25537312](https://doi.org/10.5281/zenodo.25537312)

[英文全文](minimum-modulus-10000-density-lower-bound.pdf) · [中文全文](minimum-modulus-10000-density-lower-bound.pdf#page=9) · [TeX 源码](minimum-modulus-10000-density-lower-bound.tex)

在本目录用 XeLaTeX 连续编译两次即可生成中英合订版。

若有限整数覆盖的模数两两不同且均不小于 $10000$，则模数倒数和严格大于 $2.1096$。更精确地，$\inf_{k\ge10000}\rho(k)>2.10962138$。

这里 $\rho(k)$ 对最小模数恰为 $k$ 的覆盖取下确界，空族取 $+\infty$。结论允许任意素数幂，不要求覆盖不可约，也不假设这样的覆盖存在。

先把所有允许的模数都计入扭曲测度下的覆盖概率上界，再按约数个数分配每个比较点上可扣除的部分。若模数 $m$ 实际出现，至多补回 $0.115/m$。对全表求和后，未知量只剩下模数倒数和。

## 复核

在仓库根目录运行下列命令。需要 Python 3.10 或以上版本和支持 C++17、OpenMP、unsigned __int128 的 GCC。保留 Python 和 C++ 的断言。

~~~sh
python -B verifier/checks/minimum_modulus_10000_density/check.py
~~~

[核验程序](../../verifier/checks/minimum_modulus_10000_density/check.py)检查[参数表](../../verifier/checks/minimum_modulus_10000_density/deltas_final.txt)的 SHA-256，在临时目录生成三个可执行文件，核对整数结果，最后用有理数比较下界。参数取自 [Iqbal 的 covering_90a](https://github.com/abdulrahimiqbal/verified-world-records/tree/dff144873dda1618c5ab75ef59016c7622393479/examples/covering_90a)。
