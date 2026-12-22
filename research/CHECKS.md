# 复核范围

以下是 2026 年 12 月 22 日整理档案时重新执行并通过的检查。其他文件保留原研究的验证信息。所有命令都在对应的研究环境中执行。有限搜索的上限沿用报告标明的数值。

## Lean 4.33.1

使用项目固定版本的 Mathlib 和文件对应的 OMA 模块，关闭 autoImplicit。A066023 的 R4.H1.R1.H1.R1.H2 文件在临时副本末尾追加了公理查询，结果仅含 propext、Classical.choice、Quot.sound。各文件的通过范围限于它所陈述的定理。

- [oeis-a066023/cubic/CubicBounds.lean](oeis-a066023/cubic/CubicBounds.lean)
- [oeis-a066023/seventh/SeventhFibers.lean](oeis-a066023/seventh/SeventhFibers.lean)
- [oeis-a066023/seventh/SeventhGap.lean](oeis-a066023/seventh/SeventhGap.lean)
- [oeis-a066023/seventh/oeis-a066023.R4.H1.R1.H1.R1.H2.lean](oeis-a066023/seventh/oeis-a066023.R4.H1.R1.H1.R1.H2.lean)
- [oeis-a155456/A155456Full.lean](oeis-a155456/A155456Full.lean)
- [oeis-a159629/early/A159629Clusters.lean](oeis-a159629/early/A159629Clusters.lean)
- [oeis-a159629/early/A159629Cuts.lean](oeis-a159629/early/A159629Cuts.lean)
- [oeis-a159629/reductions/oeis-a159629.R3.lean](oeis-a159629/reductions/oeis-a159629.R3.lean)
- [oeis-a240697/implications/A240697Hardness.lean](oeis-a240697/implications/A240697Hardness.lean)
- [oeis-a279498/A279498Full.lean](oeis-a279498/A279498Full.lean)

## Python

以下程序使用 Python 3 从相应文件夹按默认参数执行。A159619 的两个数据表均匹配，正确下标在 20,000 次比较中没有偏差。A279498 检查了 3,148 个局部更新。A010915 的 Schur 检验遍历了 34,820 个前缀。

- [oeis-a010915/verify_schur.py](oeis-a010915/verify_schur.py)
- [oeis-a066023/criterion/2026-12-07/verify_mixed.py](oeis-a066023/criterion/2026-12-07/verify_mixed.py)
- [oeis-a066023/cubic/check_cubic.py](oeis-a066023/cubic/check_cubic.py)
- [oeis-a066023/seventh/check_fibers.py](oeis-a066023/seventh/check_fibers.py)
- [oeis-a159619/verify_159619.py](oeis-a159619/verify_159619.py)
- [oeis-a159629/A159629-binary.py](oeis-a159629/A159629-binary.py)
- [oeis-a159629/A159629-moments.py](oeis-a159629/A159629-moments.py)
- [oeis-a159629/A159629-rightmost.py](oeis-a159629/A159629-rightmost.py)
- [oeis-a159629/blocks/CopiesCheck.py](oeis-a159629/blocks/CopiesCheck.py)
- [oeis-a177356/A177356Midpoint.py](oeis-a177356/A177356Midpoint.py)
- [oeis-a177356/A177356Overlap.py](oeis-a177356/A177356Overlap.py)
- [oeis-a177356/A177356Reverse.py](oeis-a177356/A177356Reverse.py)
- [oeis-a177356/offsets/verify.py](oeis-a177356/offsets/verify.py)
- [oeis-a240697/certificates.py](oeis-a240697/certificates.py)
- [oeis-a240697/record.py](oeis-a240697/record.py)
- [oeis-a279498/verify_A279498.py](oeis-a279498/verify_A279498.py)

## 数据完整性

[清单](FILES.tsv) 覆盖 research 目录内除清单自身外的每个文件。SHA-256 按提交的原始字节计算。A177356 的两个 .xz 文件均已解压并逐字节与原表比较。完整数据的历次计算结论保留在各题说明中。

## 同期完成的 A066023 子问题

下列文件的 SHA-256 与其对应的本地核验记录一致。这里只列出所证明的分支。

- [oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H1](oeis-a066023/steps/oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H1.lean)
- [oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H2](oeis-a066023/steps/oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H2.lean)
