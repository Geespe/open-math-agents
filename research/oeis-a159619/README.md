# A159619 与 A026491 的下标核对

按两条序列的贪心定义计算，对于 $n\ge1$，正确的对应关系是 $A159619(n)=A026491(n+1)-1$。初始值为 $4=5-1$。递推时，两边在平移后选择同一奇偶类别中严格大于前项的最小值。因此两者逐项对应。将下标换成 $n+2$ 会取到下一项，由严格递增性可知等式不成立。

[复核脚本](verify_159619.py) 从定义生成前 20,000 项，分别与附带的 [A159619](https://oeis.org/A159619/b159619.txt) 和 [A026491](https://oeis.org/A026491/b026491.txt) 数据交叉检查。数据来自 OEIS Foundation，按 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 保留来源。

原命题的反证见 agchua 的 [PR #23206](https://github.com/lefttosolve2/open-math-agents/pull/23206)。更正后的证明见 [#163928](https://github.com/lefttosolve2/open-math-agents/issues/163928) 和 [#183947](https://github.com/lefttosolve2/open-math-agents/issues/183947)。这里收录独立复核。
