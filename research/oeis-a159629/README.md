# A159629 的截点、匹配条件与计算

对种子 $m$，序列从 $m^2$ 开始，每次选取严格大于前一项且最少平方数表示长度与当前下标一致的最小整数。猜想询问每个 $m>2$ 是否最终与基准种子 2 同步。

| 种子 | 最小截点，指其后每一项都与基准相同 |
|---|---:|
| 3–4 | 15 |
| 5–6 | 35 |
| 7 | 48 |
| 8–13 | 360 |
| 14–18 | 440 |
| 19–24 | 783 |

[Lean 截点证明](windows/Cutoffs.lean) 与 [检验说明](windows/Cutoffs-and-tests.md) 给出定义和证书。种子 25 至 42 之间的同步只说明它们有一条共同尾部。[种子 43 的分离界](windows/README.md) 和更大范围的 [C++ 扫描](windows/Lines100000.txt) 都有有限截止位置。

## 三份归约

1. [R1](reductions/oeis-a159629.R1.lean) 把问题转为有限词嵌入条件。
2. [R2](reductions/oeis-a159629.R2.lean) 使用最右匹配刻画反例。参见 [匹配与增长](A159629-rightmost-and-growth.pdf)。
3. [R3](reductions/oeis-a159629.R3.lean) 比较平方采样的输出间距与集合交叠。[实验与论证](windows/SquareSamples.md) 解释了为何还要区分同一名次和不同名次的匹配。

## 专题

- [首次相遇](A159629-first-meeting.pdf) · [分离](A159629-separation.pdf) · [增长下界](A159629-global.pdf)
- [整块等待](blocks/A159629Full.md) · [远距离相关上界](blocks/A159629Far.md) · [等待总量](blocks/A159629WaitSum.md)
- [接触](blocks/A159629Contacts.md) · [复制](blocks/A159629Copies.md) · [标记](blocks/A159629Markers.md) · [反向扫描](blocks/A159629Reverse.md)
- [较早的独立证明](early/) · [有限窗口与检查程序](windows/) · [分块计算与审计记录](blocks/)
