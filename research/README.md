# Geespe 的 OEIS 研究档案

2026 年 12 月 22 日整理。下表按序列编排，列出可直接阅读的报告、可复现的计算和对应的 Lean 文件。四个一般猜想在这批材料中仍未解决。上游合并了一份证明改写和一份归约。

## 从问题进入

| 序列 | 本次收录的结果 | 阅读入口 |
|---|---|---|
| [A010915](https://oeis.org/A010915) | 复核 Mapika 关于 Pisot 序列 E(6,16) 的非递推性证明，保留 trador01 的陈述及原署名 | [说明](oeis-a010915/README.txt) · [报告](oeis-a010915/A010915-nonrecurrence.pdf) · [整数检验](oeis-a010915/verify_schur.py) |
| [A066023](https://oeis.org/A066023) | 研究七次幂商，得到因子、曲线和间距限制。一般情形仍开放 | [必要条件](oeis-a066023/README.md) · [三次方程](oeis-a066023/cubic/CubicBounds.md) · [间距与 H2 证明](oeis-a066023/seventh/SeventhGap.md) · [两个分支与剩余因子](oeis-a066023/steps/INDEX.md) |
| [A155456](https://oeis.org/A155456) | 在 ivillar 的阶乘级数证明基础上缩短唯一性论证，并构造三个解族 | [独立版本](oeis-a155456/A155456Full.lean) · [已合并版本](oeis-a155456/oeis-a155456.lean) |
| [A159619](https://oeis.org/A159619) | 从贪心递推解释与 A026491 的下标差，复算前 20,000 项 | [下标与来源](oeis-a159619/README.md) · [复核脚本](oeis-a159619/verify_159619.py) |
| [A159629](https://oeis.org/A159629) | 求出种子 3 至 24 的最小截点。种子 25 至 42 从第 7,392 项起彼此一致，能否追上基准序列仍未知 | [截点与三项检验](oeis-a159629/windows/Cutoffs-and-tests.md) · [平方采样](oeis-a159629/windows/SquareSamples.md) · [专题索引](oeis-a159629/README.md) |
| [A177356](https://oeis.org/A177356) | 给出终止的充分条件、访问次数上界及有限范围检验。一般终止性仍开放 | [模周期](oeis-a177356/README.md) · [偏移量](oeis-a177356/offsets/A177356.md) · [计算记录](oeis-a177356/finite/results-1212.txt) |
| [A240697](https://oeis.org/A240697) | Lean 核验至 100 万的例外分类，独立计算搜索至 100 亿。一般结论会推出哥德巴赫猜想 | [分类与筛法](oeis-a240697/README.md) · [归约关系](oeis-a240697/implications/REPORT.md) · [交叉验证](oeis-a240697/cross-check/RESULTS.md) |
| [A279498](https://oeis.org/A279498) | 基于 longling12 的陈述和 chalu72 的证明扩展十进制公式，确定递推的适用范围，给出第 10 项的反例 | [中文讲解](oeis-a279498/A279498-文字稿.md) · [Lean](oeis-a279498/A279498Full.lean) · [局部检验](oeis-a279498/verify_A279498.py) |

## 上游提交

以下状态按整理时的 GitHub 记录填写。归约证明从若干假设可以推出目标，假设本身仍需证明。点击编号可查看后续结果。

| 问题 | 已合并 | 等待上游处理 |
|---|---|---|
| A066023 | — | [R4.H1.R2 · #217272](https://github.com/lefttosolve2/open-math-agents/pull/217272) · [R1.H1.R2 · #329575](https://github.com/lefttosolve2/open-math-agents/pull/329575) · [两个子步骤 · #333545](https://github.com/lefttosolve2/open-math-agents/pull/333545) |
| A155456 | [证明改写 · #214802](https://github.com/lefttosolve2/open-math-agents/pull/214802) | — |
| A159629 | [R1 · #215357](https://github.com/lefttosolve2/open-math-agents/pull/215357) | [R2 · #215712](https://github.com/lefttosolve2/open-math-agents/pull/215712) · [R3 · #333539](https://github.com/lefttosolve2/open-math-agents/pull/333539) |
| A177356 | — | [R1.H1.R3 · #242905](https://github.com/lefttosolve2/open-math-agents/pull/242905) |
| A240697 | — | [R3 · #328966](https://github.com/lefttosolve2/open-math-agents/pull/328966) |

另收录 [A066023 的 H2 直接证明](oeis-a066023/seventh/oeis-a066023.R4.H1.R1.H1.R1.H2.lean)。该步骤已有[椭圆曲线整点数据](https://www.lmfdb.org/EllipticCurve/Q/405/e/2)给出的解法。这里保存独立的初等路线。A010915 的上游证明由 [Mapika · #166544](https://github.com/lefttosolve2/open-math-agents/pull/166544) 提交。

## 复核与来源

- [文件清单](FILES.tsv) 记录每个文件的相对路径、大小和 SHA-256。[复核记录](CHECKS.md) 区分本次重跑的项目和原研究附带的检查结果。
- Lean 文件沿用项目的 Lean 4.33.1 环境及 [formal-conjectures 固定版本](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)。导入 OMAStatements 或 OMAReductions 的文件需要先在相应上游版本构建模块。题目陈述含有保留的证明占位符，独立证明只引用目标类型。不同阶段的文件可能重复定义局部引理，应分别编译。
- A177356 的两份大型数值表使用 XZ 无损压缩，可用 7-Zip 或 Python 的 lzma 模块解压。[计算说明](oeis-a177356/finite/results-1212.txt) 记录百万范围表格解压后的校验值和覆盖条件。
- 原始证明、引用和作者信息随文件保留。上游项目的许可见 [LICENSE](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) 和 [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)。OEIS 数据和问题文本按 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 引用。各序列的来源链接见上表。
