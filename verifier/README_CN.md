# C++ 覆盖检验器

[English](README.md) | 简体中文

本目录收录本项目的 C++ 命令行检验器源码。以下三个入口对应《抽象覆盖系统框架》的两个算例。从本目录运行，使用带 libstdc++ 的 GNU C++ 编译器。

## 构建

Linux（GCC，C++23）：

```sh
g++ -std=c++23 -O1 src/covering.cpp -o covering
```

Windows（MinGW-w64，在其工具链终端运行）：

```powershell
g++ -std=c++23 -O1 src/covering.cpp -o covering.exe -lshell32
```

## 复算

| 命令 | 输入与可核对的输出 |
|---|---|
| `./covering --classic` | §4.2 的两个表达式块。逐步输出求并到全体、求差到空集的两条轨迹。 |
| `./covering --box-file examples/finite_classic.box` | 同一组五类的显式前缀。检查模互异、逐格计数和前缀决策图，输出 `12/12`、精确测度 `1/1` 及证书重放结果。 |
| `./covering --baseline` | §5.1 五叉与七叉箭头的展开式。检查十二族深度向量互异及全部有限退出类型，输出 `48/48`。由骨架取得有限覆盖的数学依据见定理 1。 |

在 Windows PowerShell 中将命令开头的 `./covering` 换成 `.\covering.exe`。[五类输入文件](examples/finite_classic.box) 按二叉、三叉两轴列出每一叶的词。

## 多项式环

从仓库根目录运行以下 Python 复算程序。

~~~sh
python -B verifier/checks/verify_exit_constructions.py
python -B verifier/checks/verify_f2_degree_seven.py
python -B verifier/checks/verify_f2_degree_eight.py
python -B verifier/checks/verify_f3_degree_three.py
python -B verifier/checks/verify_polynomial_large.py
python -B verifier/checks/verify_q11_linear_degree_split.py
python -B verifier/checks/f9_root_overlap.py --full
~~~

《有限域上具有大最小模次数的覆盖系统》的下列三项检查依次复算第 5.4 节的 $103$ 个八次模、第 7.3 节的五个三次模及第 8 节的五组上界。请保留 Python 断言。[二元域 Lean 证明](leanF2/README.md)

~~~sh
python -B verifier/checks/verify_four_degree_constructions.py
python -B verifier/checks/f3_five_joint.py
python -B verifier/checks/verify_degree_credits.py
~~~

第一条读取已随仓库提供的出口表，核对三至五元域的基本有限构造。中间三条分别针对二元域次数七、次数八及三元域次数三。最后三条分别复算 $q\ge13$、$q=11$ 和 $q=9$ 的严格上界。九元域的完整复算需要支持有符号 128 位整数的 GNU C++17。[固定区间证书](examples/q11_certificate.json)

### 有限域上多项式环的覆盖重数

[论文附录 A](../papers/polynomial-ring-multiplicity/polynomial-ring-multiplicity.pdf#page=22) 给出箭头展开和数值界的计算方法。从仓库根目录运行以下命令，依次核验有限构造、逐轴期望上界和五元域的三重排除。使用 Python 3.10 或以上版本，第三条还需支持有符号 128 位整数的 C++17 编译器 g++。

~~~sh
python -B verifier/checks/polynomial_multiplicity/fq_multicover.py
python -B verifier/checks/polynomial_multiplicity/verify_pointwise_multiplicity.py
python -B verifier/checks/polynomial_multiplicity/verify_f5_three_exclusion.py
~~~

## 分圆整数环

从仓库根目录运行。前一条核对正面构造，后四条复算一般分圆环、一般最大实子域及两个小环的排除。第三条需要支持 C++17 的 G++，最后一条需要 NumPy、Numba、mpmath。

~~~sh
python -B verifier/checks/verify_exit_constructions.py --cyclotomic
python -B verifier/checks/cyclotomic/verify_general_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_all_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_real_cyclotomic.py
python -B verifier/checks/cyclotomic/verify_small_real.py
~~~

## 对称性破缺

从仓库根目录运行 `python -B verifier/checks/verify_exit_constructions.py`。输出中的 `Squarefree side 20 21 uncovered: 4` 核对显式排布达到四个漏格。

## 最小模数为 6 的覆盖系统密度上界

从仓库根目录运行以下命令，使用 Python 3.10 或更高版本的标准库并启用断言。[总核验程序](checks/minimum_modulus_6/verify_all.py) 用整数和有理数核对分支表、指数限制及各次替换的费用。有限逐点覆盖由引理 1 证明，无须枚举收尾后的全部剩余类。

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_all.py
~~~

附录 A.5 的最后两种分配可另行复算。

~~~sh
python -B verifier/checks/minimum_modulus_6/verify_density_six_partial.py
python -B verifier/checks/minimum_modulus_6/verify_density_six_concentrated.py
~~~

## 最小模数为 6 的覆盖系统密度下界

从仓库根目录运行以下命令，保留 Python 断言。[核验程序](checks/verify_density_lower_bound.py) 使用标准库中的整数与有理数运算，核对[论文附录 A](../papers/minimum-modulus-6-density-lower-bound/minimum-modulus-6-density-lower-bound.pdf#page=18) 的重抽样参数、网格求和与无穷尾上界。末行 `gap` 约为 $0.00250048225544$，对应定理 1 的下界超过 $1$ 的部分。

~~~sh
python -B verifier/checks/verify_density_lower_bound.py
~~~

## 最小模数构造表

程序直接读取论文源码 `papers/minimum-modulus-48/minimum-modulus-48.tex` 中的附录 A。从仓库根目录运行 `python -B verifier/checks/read_construction_tables.py`。需要支持 C++23 的 G++。程序逐块比较 中英文 TeX 表格的读取结果与随仓库提供的三份有序树表达式。此项比较核验的是转录一致性。

## 最小模数 48 的 Lean 证明

从仓库根目录运行以下命令。输入、工具链及证明范围见[最小模数为 48 的整数覆盖系统](../papers/minimum-modulus-48/README_CN.md)。

~~~text
python -B verifier/lean48/verify.py
~~~
