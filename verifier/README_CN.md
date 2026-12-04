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
python -B verifier/checks/verify_q11_linear_degree_split.py
~~~

第一条读取已随仓库提供的出口表，核对三至五元域的基本有限构造。中间三条分别针对二元域次数七、次数八及三元域次数三。最后一条复算 $q=11$ 的严格上界。[固定区间证书](examples/q11_certificate.json)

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

## 最小模数构造表

从仓库根目录运行 `python -B verifier/checks/read_construction_tables.py`。需要支持 C++23 的 G++。程序逐块比较 Markdown 读取结果与随仓库提供的三份有序树表达式。此项比较核验的是转录一致性。
