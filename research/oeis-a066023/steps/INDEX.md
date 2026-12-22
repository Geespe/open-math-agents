# A066023 的两个分支与剩余因子

[上游归约](https://github.com/lefttosolve2/open-math-agents/pull/281350) 中的两个假设按参数 $j$ 分段。两份证明分别对应 $j\le1023$ 和 $1023<j$，包括了边界值 1023。论证对六种可能的标签使用同一组二次不等式和小模数计算。

| 分支 | 提交文件 | 本地检查 |
|---|---|---|
| H1 | [较小参数](oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H1.lean) | [检查记录](oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H1.verdict.json) |
| H2 | [较大参数](oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H2.lean) | [检查记录](oeis-a066023.R3.H2.R3.H1.R1.H1.R1.H2.verdict.json) |

[PR #333545](https://github.com/lefttosolve2/open-math-agents/pull/333545) 包含以上两份文件。上游还需核对与先前 [PR #295705](https://github.com/lefttosolve2/open-math-agents/pull/295705) 中同一 H1 目标的重合情况。

## 不要求剩余因子为素数幂的情形

令 $1<n<m<n^3$ 且 $n^7+1$ 整除 $m^7+1$。记 $F=(n^7+1)/(n+1)$，$S=F/\gcd(F,n^5-m)$。在 $S\le n^2$ 这一条件下，[独立的 Lean 文件](SeventhQuadratics.lean) 给出两个结论。

- no_common_label 排除六个候选标签中任何一个对应的差被整个 $S$ 整除。
- two_distinct_labels 给出 $S$ 的两个不同素因子。它们均模 7 余 1，其完整素数幂对应不同的标签。

[公理检查记录](QuadraticsAudit.txt) 列出了两个定理使用的公理。以上结论限制了可能的反例，A066023 的一般情形仍然开放。
