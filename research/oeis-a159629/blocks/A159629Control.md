# A159629　固定种子的根差和两平方等待差

采用 [OEIS A159629](https://oeis.org/A159629) 的正下标约定。$c(x)$ 为表示 $x$ 最少所需的平方数个数。$S_m(1)=m^2$，以后取大于上一项且标签等于 $c(n)$ 的最小整数。$S_2$ 是基准序列。记
\[
 w_m(i)=[c(i)=2]\big(S_m(i)-S_m(i-1)-1\big),\quad
 W_m(n)=\sum_{i=2}^n w_m(i),\quad R_m(k)=\sqrt{S_m(k^2)}.
\]
平方数只需一个平方，所以平方输入处的等待不计入 $W$。下文固定 $m\ge b\ge1$，写
\[
 G_k=R_m(k)-R_b(k)\ge0,\qquad \Delta(n)=W_m(n)-W_b(n).
\]
若两条轨迹相遇，则从该点起相同，$\Delta$ 也从此恒定。本文讨论它的逆向及定量形式。

**主要进展**　[上次第 5 节](A159629Markers.md)在 $W_m(n)\sim n$ 且 $R_m(k)/k\to2$ 下，证明从未相遇且累计差有界时，根差在密度意义下逃离任意有界区间。这里去掉这两个渐近假设。更具体地，对每个固定 $B\ge1$ 和 $0<\beta<1/4$，在**任意连续 $K$ 个平方块**中，除去 $o(K)$ 个 $k$ 后都有
\[
 \boxed{\quad 1\le G_k\le B\quad\Longrightarrow\quad
 \max_{k^2<i<(k+1)^2}|w_m(i)-w_b(i)|>(\log K)^\beta.\quad} \tag{1}
\]
结论使用两条从各自种子出发的实际贪心轨迹。例外数的界对起点一致，分母是全部 $K$ 个块。若正小根差只出现在极少量的块，不能保证它们有任何一个落在例外集之外。

特别地，若对某个固定 $B$，$G_k\le B$ 的集合有正上 Banach 密度，即在任意长的区间中能找到它占固定正比例的情形，则
\[
 \boxed{\text{两条轨迹相遇}\quad\Longleftrightarrow\quad
 \Delta\text{ 有界}\quad\Longleftrightarrow\quad
 \Delta\text{ 最终恒定}.} \tag{2}
\]
因为未相遇时 $G_k>0$，可找到任意长的区间含正比例的正小根差。对满足 (1) 的块，$\Delta(i)-\Delta(i-1)=w_m(i)-w_b(i)$，所以至少一个端点的绝对值大于 $(\log K)^\beta/2$。事实上在未相遇且上述集合有正的通常上密度时，对每个 $\beta<1/4$ 都有 $\limsup|\Delta(n)|/(\log n)^\beta=\infty$，只需在二倍区间 $[K,2K)$ 上对稍大的指数用 (1)。一般的 Banach 密度版本只保证相对于区间长度的下界。

这里正上 Banach 密度只需某一列长度趋于无穷的区间满足占比下界，允许这些区间彼此远离。

本文还给出临界渐近条件的等价判据、所有前缀的双边控制，以及累计差有界时更强的根差整除结论。**仍未证明实际的 $W_m(n)\sim n$、$R_m(k)/k\to2$ 或任意固定种子的累计差有界。** 下文渐近论证属于普通数学。[Lean 文件](A159629Control.lean)只验证标出的有限引理。

## 1　不要求渐近条件的逐块不等式

第 $k$ 块从输入 $k^2$ 后开始，到下一平方前为止。令
\[
 B_{m,k}=W_m((k+1)^2)-W_m(k^2),\qquad
 V_{m,k}=\sum_{\substack{k^2<i<(k+1)^2\\c(i)\in\{3,4\}}}
       (S_m(i)-S_m(i-1)-1).
\]
写 $C_{m,k}=B_{m,k}+V_{m,k}$，$d_{m,k}=R_m(k+1)-R_m(k)$。以下用到的旧结果如下。

* 对固定种子，$R_m(k)=O_m(k)$，$1\le d_{m,k}\le D$，其中 $D$ 绝对有界。见[相邻根增量证明](../A159629-separation.tex)第 6、7 节。这给出 $C_{m,k}=O_m(k)$。
* 同文第 8 节给出 $V_{m,k}\ll_m k/\log\log k$（大 $k$）。所以 $\mathcal V_m(K)=\sum_{k<K}V_{m,k}\ll_m K^2/\log\log K$。以下对 $k<K$ 求和都从 $1$ 开始。

写 $r=R_m(k),s=R_m(k+1)$。最后一个内部落点在 $(s-1)^2$ 与 $s^2$ 之间，由贪心性有精确余项
\[
 r^2+2k+C_{m,k}=(s-1)^2+z_k,\qquad 0\le z_k\le2(s-1).
\]
这就是 **exact_remainder**。设 $A_k=r-k$，直接展开得
\[
 C_{m,k}=A_{k+1}^2-A_k^2+2k(d_{m,k}-2)+z_k .
\]
当 $d_{m,k}=1$ 时 $z_k=2k+C_{m,k}$，多出的负项完全抵消。

### 1.1　两条轨迹的比较

设 $X_k=(B_{m,k}-B_{b,k})_+$，其中 $x_+=\max(x,0)$。逐块有
\[
 \boxed{(G_{k+1}^2-G_k^2)_+ +2R_b(k)(G_{k+1}-G_k-1)_+
 \le X_k+V_{m,k}.} \tag{3}
\]
这是 **growth_two**。当 $G_{k+1}\le G_k$ 时显然。否则记较小根为 $r$，较大根为 $r+g$，两者增量为 $a$ 和 $a+1+l$，$a\ge1,l\ge0$。令 $x,y$ 分别是两边读完块内输入的前进长度。于是
\[
 x\le(r+a)^2-r^2-1,\quad
 y\ge(r+g+a+l)^2-(r+g)^2.
\]
相减给出
\[
 y-x\ge(g+l+1)^2-g^2+2rl+2(a-1)(g+l).
\]
而 $y-x=C_{m,k}-C_{b,k}\le X_k+V_{m,k}$。特别地
\[
 \begin{split}
 G_K^2+\sum_{k<K}2R_b(k)(G_{k+1}-G_k-1)_+
 &\le (m-b)^2+\sum_{k<K}X_k+\mathcal V_m(K),\\
 2G_K &\le\max\{2(m-b),\ 1+\max_{k<K}(X_k+V_{m,k})\}\quad(K\ge2).
 \end{split} \tag{4}
\]
第二式用到增长时 $G_{k+1}^2-G_k^2\ge2G_{k+1}-1$。见 **prefix_growth**、**growth_cap**、**max_growth**。$X_k$ 正是 $\Delta$ 在相邻平方处的正增量，故无条件有
\[
 G_K\le\max_{n\le K^2}|\Delta(n)|+O_{m,b}(K/\log\log K).
\]
若 $\Delta(n)=o(\sqrt n)$，则 $G_K=o(K)$，两条轨迹的根比值 $R_m(K)/K$ 与 $R_b(K)/K$ 相差 $o(1)$。

### 1.2　临界值两侧

记
\[
 L_{m,k}=(2k-B_{m,k})_+,\quad U_{m,k}=(B_{m,k}-2k)_+,\quad
 \mathcal L_m(K)=\sum_{k<K}L_{m,k},\quad\mathcal U_m(K)=\sum_{k<K}U_{m,k}.
\]
设 $h_k=(2k-R_m(k))_+$、$p_k=(R_m(k)-2k)_+$。则
\[
 \begin{aligned}
 h_K^2 &\le h_1^2+K-1+\mathcal L_m(K),\\
 p_K^2+\sum_{k<K}4k(p_{k+1}-p_k)_+
 &\le p_1^2+\mathcal U_m(K)+\mathcal V_m(K),\\
 W_m(K^2)-K(K-1)&=\mathcal U_m(K)-\mathcal L_m(K).
 \end{aligned} \tag{5}
\]
第一式中，$h_k$ 增大只能是根步长 1，增量也是 1。此时 $C_{m,k}\le2(R_m(k)-k)$，故 $2h_k+V_{m,k}\le L_{m,k}$。第二式在 $p_{k+1}>p_k$ 时，把 (3) 的代数计算用于 $r=2k,g=p_k,a=2,x=8k,y=2k+C_{m,k}$。的确，$r^2+x<(r+2)^2$，且把实际起点根上调到 $r+g$ 仍满足较大根的落点下界。这样给出的 $4kl+6k$ 足以支付 $4k(l+1)$。最后一式直接求和。Lean 中见 **short_step**、**short_charge**、**over_charge**、**prefix_short**、**prefix_over**、**two_balance**。

对所有 $k^2\le n\le(k+1)^2$ 有
\[
 -2k-\mathcal U_b(k+1)-\mathcal L_m(k+1)
 \le\Delta(n)\le2k+\mathcal U_m(k+1)+\mathcal L_b(k+1). \tag{6}
\]
只需在上界取 $W_m((k+1)^2)-W_b(k^2)$，下界交换角色。相应的平方端点正变差 $\sum_{j\le k}X_j$ 至多为 $\mathcal U_m(k+1)+\mathcal L_b(k+1)$。见 **comparison_all**、**variation_bound**。

### 1.3　同时得到两个渐近条件的充要判据

对任一固定 $m\ge1$，
\[
 \boxed{\quad W_m(n)\sim n,\quad R_m(k)/k\to2
 \quad\Longleftrightarrow\quad
 \sum_{k<K}|B_{m,k}-2k|=o(K^2).\quad} \tag{7}
\]
右推左由 (5) 和 $W_m$ 单调性。在左侧假设下，[前一份的 prefix_charge](A159629WaitSum.md) 给出
\[
 \sum_{k<K}2k(d_{m,k}-2)_+
 \le(m-1)^2+W_m(K^2)+\mathcal V_m(K)-(R_m(K)-K)^2=o(K^2).
\]
在 $k\ge\eta K$ 上去掉权重，在前段用 $d_{m,k}\le D$，再令 $\eta\downarrow0$，得 $\sum(d_{m,k}-2)_+=o(K)$。又 $\sum(d_{m,k}-2)=o(K)$，故 $d_{m,k}=1$ 的块只有 $o(K)$ 个。其余块由 $(s-1)^2\le r^2+2k+C_{m,k}$ 得 $C_{m,k}\ge 2r+1-2k$，因而 $L_{m,k}\le2h_k+V_{m,k}$。求和得到 $\mathcal L_m(K)=o(K^2)$，由 (5) 得 $\mathcal U_m(K)=o(K^2)$。

由 $B_{m,k}=O_m(k)$，(7) 右侧还等价于对每个固定 $\epsilon>0$，满足 $|B_{m,k}/(2k)-1|>\epsilon$ 的块有自然密度零。正向先去掉 $k<\eta K$，逆向把例外块按 $O_m(K)$ 计。这使问题归结到整块等待的集中程度。只知道 $W_m(n)\sim n$ 时，尚不能排除正负误差抵消。

## 2　从前缀等待差读出平方差的剩余类

以下证明 (1) 所需的局部结论。称根 $u$ 的前 $H$ 位稀疏，是指 $H\le2u$ 且
\[
 1\le i\le H\ \Longrightarrow\
 \big(c(u^2+i)=2\ \Longleftrightarrow\ i\text{ 为平方数}\big).
\]
在这样的前缀中，除平方偏移外只需知道二值序列 $\chi(x)=[c(x)=4]$。由三平方定理，$\chi(x)=1$ 当且仅当 $x=4^a(8b+7)$。

**局部引理。** 令 $Q=4^u,\ J=\lceil Q u^{1/4}\rceil,\ L=\log_4 J,\ T=J/L$。存在绝对常数 $M$（取足够大的固定 4 的幂）及 $C$，使得以下命题对充分大的 $u$ 成立。设 $k\le r\le s$，三个根 $k,r,s$ 的前 $4J^2$ 位均稀疏。从 $r^2,s^2$ 开始分别匹配 $k^2$ 后的请求。如果每个平方偏移 $j^2$（$1\le j\le J$）上两次跳过数之差的绝对值都不超过 $J/L^2$，则
\[
 \operatorname{dist}(s^2-r^2,P\mathbb Z)\le CT,\qquad P=Q/M. \tag{8}
\]
这里 $T=o(P)$。此前只在一条轨迹逐位对齐时得到了两边等待的分离。下述关键步骤处理两条都已错位的情形。

### 2.1　二值匹配给出的精度

取 $A=13/8$ 及 $\gamma=(L-\log_4 L)/A$。以下使用[二值匹配证明](../A159629-binary.tex)第 1 至 5 节的两项结论。该证明所用的[有限递推](../A159629-binary.py)已[重新核对](ControlBinaryCheck.txt)。

1. 任意起点匹配 $h$ 个连续二值位，最少跳过数至多
   $A h/(\log_4 h-\log_4\log_4 h+O(1))$。
2. 取连续 $N$ 个位移 $d$。在一个位移上匹配至首次二值失配，然后跳过一个输出位置改用下一位移。去掉其中能被严格大于 $N$ 的最小 4 的幂整除的位移（若有），其余位移按序作用能读
   $N\log_4 N/A+O(N)$ 位。任意匹配在这些其余位移上的总进度也不超过这个上界，即使利用了被去掉的位移。每个非零位移 $d$ 单独能匹配的长度严格小于 $8\cdot4^{v_4(d)}$，其中 $v_4(d)=\max\{a:4^a\mid d\}$。

对 $0\le N\le C_0 T$，取 $0\log 0=0$，有 $N\log_4 N/A=\gamma N+O_{C_0}(T)$。下文按需要把二值词延长，所有真正使用的匹配都留在给定稀疏前缀内。如果已在匹配中用到某个位移，再从下一位移开始用结论 2，其下界不依赖新的输入起点。

用 $r$ 开始时，令 $F(i)$ 表示读完 $i$ 个请求时的输出。由[上次第 1.2、3 节](A159629Markers.md)的包络及整数递推，写成
\[
 F(j^2)=r^2+(j+t_j)^2,\qquad
 D_j=F(j^2)-(k^2+j^2)=r^2-k^2+2jt_j+t_j^2.
\]
$t_j$ 非负且不减，$t_j=o(j)$ 对大 $j$ 一致成立。记从 $j^2$ 到下一平方偏移之前的 $2j$ 个 3、4 请求的总跳过数为 $e_j$，下一个平方偏移请求的跳过数为 $w_{j+1}$。对充分大的 $j$，
\[
 \epsilon_j=t_{j+1}-t_j=[e_j>2t_j],\qquad
 w_{j+1}=2t_j-e_j+(2j+2t_j+3)\epsilon_j. \tag{9}
\]
因 $e_j=o(j)$ 至多越过一个输出标记。对第二条轨迹用撇号。这里 $w_{j+1}$ 的下标指第几个平方偏移，与全文开头用实际输入作下标的 $w_m(i)$ 相区分。

需要比 $t_j\sim Aj/\log_4 j$ 略精确的界。对 $J/10\le j<J$ 有
\[
 e_j\le 2j/\gamma+O(T/L),\qquad t_j\le j/\gamma+O(T/L). \tag{10}
\]
对第一式，先读二值词。若用到了下一个目标平方偏移，则彼时已读完至少 $2j-O(T)$ 位。放弃该位并重读剩余的 $O(T)$ 位，额外花费 $1+O(T/L)$，且不会遇到再下一个平方偏移。对第二式，在最后一次上升前用 $2t_i<e_i$。这里对 $1\le i\le j$ 可统一使用二值长度 $2j$ 的上界，或对大 $i$ 用 $2Ai/(\log_4 i-\log_4\log_4 i-C_1)$ 的最终单调性，有限个小 $i$ 由统一的匹配界处理。

若 $t_{\lfloor J/3\rfloor}>0$，则在 $J/2\le j\le J$ 上有
\[
 t_j=j/\gamma+O(T/L). \tag{11}
\]
为证下界，取 $Q_0$ 为刚超过 $100T$ 的 4 的幂。若 $[D_i,D_i+e_i]$ 不含 $Q_0$ 的倍数，结论 2 中单个被去掉的位移至多产生 $8Q_0=O(T)$ 的进度，故 $2i\le\gamma(e_i+1)+O(T)$。因此对 $J/3<i<J$，若 $0<t_i<i/\gamma-C_2 T/L$，且 $C_2$ 足够大，此后三个间隔不可能都不上升。否则 $t$ 固定，三个 $e$ 都至多为 $2t$，首尾两个位移区间必须各含一个 $Q_0$ 的倍数。它们分别包含在 $[D_i,D_i+2t]$ 和 $[D_i+4t,D_i+6t]$ 中，无法同时满足要求。若某 $j$ 低于 (11) 下界，向前取 $\lfloor10T\rfloor$ 个间隔，因 $10T/\gamma=O(T/L)$，只要把下界常数加大，这段内每三步就至少上升一次，与 $t_j\le(13/8+o(1))T$ 矛盾。

### 2.2　跳跃同步与常值段

若在 $j=\lfloor J/5\rfloor$ 时两边 $t$ 均为零，则两边此前每一步都前进 1。于是两个输出词在相同偏移处的 $\chi$ 位连续相等至少 $\lfloor J/5\rfloor^2$ 次。若 $s=r$ 结论显然，否则由单个位移的长度界 $P\mid(s^2-r^2)$。

其余情形至少一边在此时已错位。由 (9)，当 $j\ge\lceil4J/L^2\rceil$ 时，单次跳过数在上升时至少为 $2j-o(j)$，不上升时至多 $o(j)$，因此两边的 $\epsilon_j$ 必然一致。见 **distinguish_jump**。于是这一段内
\[
 t'_j-t_j=h,\qquad |h|=O(J/L^3). \tag{12}
\]
在该段起点用 $t_i=O(i/\log i)$ 即得第二式。已错位的一边在 $j=\lfloor J/3\rfloor$ 时已有 $\gg T$ 的移位，这由 (11) 证明中同样的向前窗口给出，窗口仍落在 $J/5$ 之后。故另一边此时也已错位，两边在 $[J/2,J]$ 上均满足 (11)。

记 $\delta=s^2-r^2$。假设 $h\ne0$，或者 $h=0$ 且 $\operatorname{dist}(\delta,P\mathbb Z)>100T$。这两种情形下，除 $o(J)$ 个 $j\in[J/2,J)$ 外都有
\[
 \operatorname{dist}(D'_j-D_j,P\mathbb Z)>100T,\qquad
 D'_j-D_j=\delta+2h(j+t_j)+h^2. \tag{13}
\]
当 $h\ne0$，右边单调，相邻差的绝对值在 $2|h|$ 和 $4|h|$ 之间。例外数为
$O((1+|h|J/P)(1+T/|h|))=o(J)$，这里用了 (12) 及 $T=o(P)$。

下面选一段 $t_j=t$ 的常值段，使得 (13) 在所用部分均成立，且
\[
 1/1000\le\{Q/t\}\le2/1000 . \tag{14}
\]
花括号为小数部分。具体地，取整数 $t$ 落在 $[0.6J/\gamma,0.9J/\gamma]$。这时 $Q/t\asymp L^{3/4}$，在所取区间的取值范围宽度也与 $L^{3/4}$ 同阶。把 (14) 拉回 $t$ 轴，得到 $O(L^{3/4})$ 个区间，总长度 $\gg T$，因为 $|dt/d(Q/t)|=t^2/Q\asymp T^2/Q$。由 (11)，每个区间 $[a,b]$ 至少对应 $\gamma(b-a)-O(T+L)$ 个 $j$。总误差 $O(L^{3/4}(T+L))=o(J)$。故满足 (14) 的 $j$ 有 $\gg J$ 个。

总常值段数为 $O(T)$，去掉每段最后 $\lceil L^{7/8}\rceil$ 个位置只损失 $o(J)$ 个。去掉 (13) 的例外后取一个剩余的 $j_0$。从这里往后 $\lfloor L^{7/8}\rfloor$ 步中 $t,t'$ 固定，而且 $D'_j-D_j$ 改变至多 $2|h|L^{7/8}=o(T)$。故这段内 (13) 右边的距离下界可取 $90T$。

### 2.3　一段内必有一次很长的二值匹配

对整数 $p$，令
\[
 x_p=\frac{2Qp-(r^2-k^2)-t^2}{2t},\quad j_p=\lfloor x_p\rfloor,\quad
 v_p=2Qp-D_{j_p}=2t\{x_p\}.
\]
因为 $x_{p+1}-x_p=Q/t\asymp L^{3/4}$，上述段内可容纳任意固定个数的连续 $p$。由 (14)，每步小数部分按模 1 增加 $0.001$ 至 $0.002$，故可选连续 16 个 $p$，均有 $1/4\le\{x_p\}\le1/2$。于是 $t/2\le v_p\le t$。

从 $j_p^2$ 对应的落点后开始，先只看二值词。在位移 $D_{j_p}$ 到 $2Qp-1$ 上逐次贪心匹配。因 $v_p=O(T)=o(Q)$，严格大于 $v_p$ 的最小 4 的幂整除 $2Qp$，此前 $v_p$ 个位移中没有需要删去的倍数。到达位移 $2Qp$ 时，待读输入的位置为
\[
 z_p=k^2+j_p^2+1+\gamma v_p+O(T)
     =k^2+1+x_p^2+O(T). \tag{15}
\]
第二个等号用 $j_p=\gamma t+O(T)$，以及 $0\le x_p-j_p<1$。第一段进度为 $2j_p\{x_p\}+O(T)$，离终点还有足够余量。

**断言**　在这 16 个 $p$ 中，至少有一次在位移 $2Qp$ 上能直接读 $\kappa Q$ 位，取固定 $\kappa=1/100$ 即可。若 $Q$ 不整除待读位置 $z$，则 $\chi(z)=\chi(z+2Qp)$，因为去掉 4 的因子后模 8 不变。在 $z=Q a$ 处则比较 $\chi(a)$ 与 $\chi(a+2p)$。若断言失败，每个 $p$ 都有整数 $a_p$ 满足
\[
 0\le Q a_p-z_p<\kappa Q,\qquad \chi(a_p)\ne\chi(a_p+2p).
\]
由 (15)，$a_p$ 与 $(k^2+1+x_p^2)/Q$ 相差至多 $\kappa+o(1)$。后者的二阶差分是 $2(Q/t)^2/Q=o(1)$。所以整数 $a_p$ 的二阶差分绝对值小于 1，必为零。这个取整原理见 **progression_rounding**。

这给出两段长 16 的正整数等差数列，公差为 $a$ 和 $a+2$，其 $\chi$ 值逐项互补。下面说明不可能。

* 公差奇数时，每 8 项中只有模 8 为 $0,4,7$ 的项可能为 1，故每段最多 6 个 1。
* 公差为 $2\bmod4$ 时，16 项走遍模 32 下一个奇偶类。奇数类有 4 个 1。偶数类只有 $0,16,28\bmod32$ 可能为 1，且 $28$ 一定为 1。因此该段至少有一个 1，至多 4 个。
* 公差为 4 的倍数时，若首项也被 4 整除，就把数列逐项除以 4，$\chi$ 不变。不断约去后，或者回到前两种情形，或者首项不被 4 整除而公差是 4 的倍数，此时序列的位恒定或交替。零公差直接给恒定位。

两公差若都奇，合计不满 16 个 1。若都偶，其中一个为 $2\bmod4$，另一段必须有 12 至 15 个 1，也不可能。断言得证。

### 2.4　由一次长匹配得到等待差

固定断言给出的 $p$，写 $j=j_p$。第一条轨迹有
\[
 e_j\le 2t-\lfloor c_0 Q/L\rfloor \tag{16}
\]
其中 $c_0>0$ 为足够小的绝对常数。确实，分配 $N=2t-\lfloor c_0 Q/L\rfloor$ 个二值跳过，$N>v_p$。用结论 2 分别估计位移 $2Qp$ 两侧的进度，加上该位移自身的进度，能读至少
\[
 \gamma N+\kappa Q-O(T)\ge 2j.
\]
这里用了 $2\gamma t=2j+O(T)$、$T=o(Q)$，可取 $c_0=\kappa/10$。在 $2j+N$ 个输出位置内尚未到下一个目标平方偏移，故这也是真实 3、4 匹配的上界。

第二条轨迹的位移区间 $[D'_j,D'_j+e'_j]$ 不含 $P$ 的倍数。因为 $D_j=2Qp-v_p$，而 $v_p\le t<3T,\ e'_j<5T$，并且已保证两条初始位移之差离 $P\mathbb Z$ 超过 $90T$。结论 2 中可能去掉的位移至多贡献 $8P$ 位。所以
\[
 2j\le\gamma(e'_j+1)+O(T)+8P.
\]
取固定的 $M$ 足够大，使 $8P=8Q/M$ 的代价在除以 $\gamma$ 后小于 $c_0 Q/(4L)$，再取 $u$ 充分大。由 (11) 得
\[
 e'_j\ge2t'_j-c_0 Q/(2L).
\]
两边都在常值段内，(9) 给 $w_{j+1}-w'_{j+1}\ge c_0 Q/(2L)-1>J/L^2$，矛盾。见 **wait_separation**。故 (13) 前的两种情形都被排除，局部引理 (8) 得证。

## 3　应用于实际固定种子

### 3.1　逐个尺度限制平方差

以下在 $N\le k<N+K$ 上作计数，$N\ge1$ 任意，所有例外数上界对 $N$ 一致。令 $X=\log K$。对 $0<\alpha<1/4$，取最大的 $u$ 使 $J=\lceil4^u u^{1/4}\rceil\le X^\alpha$。于是
\[
 J\asymp X^\alpha,\qquad P=4^u/M\asymp X^\alpha/(\log X)^{1/4}.
\]
对每个固定 $\eta>0$，除了
\[
 O_{m,b,\alpha,\eta}\big(K X^{-1/2+2\alpha+\eta}\big) \tag{17}
\]
个 $k$，根 $k,r=R_b(k),s=R_m(k)$ 的前 $4J^2$ 位均稀疏。这里使用[上次第 1.1 节](A159629Markers.md)对单个非平方偏移的估计，在筛法中独立选择参数。具体地，对每个 $i\le4J^2$ 的非平方偏移，取 $y=\exp(X^\epsilon)$，$z=K^{1/(1000\log\log K)}$，$0<\epsilon<\min(1, \eta)$。模数 $8\,\mathrm{sqfree}(i)$ 中的 $\mathrm{sqfree}$ 表示去掉平方因子后的无平方因子部分，模数至多为 $(\log y)^{O_{\alpha,\epsilon}(1)}$。[Siegel–Walfisz 定理](https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem)及该节的容斥给单个偏移的例外数 $O(K\sqrt{\log X}\,X^{-1/2+\epsilon/2})$。对 $O(X^{2\alpha})$ 个偏移求和即得 (17)。这里有一个对起点一致的细节。首先去掉 $k<2J^2$ 的至多 $2J^2$ 个块以保证前缀长度。对筛法中的每个无平方因子乘积 $q$，在任意长度 $Y$ 的整区间内，指定一个模 $q^2$ 的类都出现 $Y/q^2+O(1)$ 次，因此每个乘积的总误差 $O(q^2)$ 与起点无关。截断容斥的误差和也一样。素数分布估计所用模数只依赖于偏移 $i$。而两列输出根严格递增，且由步长界 $D$，每一列的 $K$ 个值都在某个长度至多 $DK+1$ 的区间内，即使区间起点远大于 $K$ 也能用该筛法。故三个根的例外数满足 (17)，无需任何随机性。固定多个相邻窗口的并集同样适用。

设在一个稀疏块中，第 2 节涉及的全部单次跳过差绝对值至多为 $B_0\ge1$。只要 $J/L^2\ge B_0$，就可使用局部引理。在所有满足此条件的较小尺度上也可使用，因为所需前缀更短。选起始尺度 $u_0$，使局部引理已有效，$J_0/(\log_4 J_0)^2\ge B_0$，且可取 $J_0\ll (1+B_0)\log^2(2+B_0)$。相邻模数恰差 4 倍，(8) 的误差是模数的 $o(1)$ 倍。因此不同尺度得到的最小绝对剩余必须是同一个整数。具体地，相邻两个剩余之差被较小模数整除，而绝对值之和小于较小模数。见 **nested_residues**。于是最大尺度上
\[
 s^2-r^2\equiv e_k\pmod P,\qquad |e_k|\le E,\qquad
 E\ll (1+B_0)\log(2+B_0). \tag{18}
\]
这里和下文取 $E$ 为满足上界的整数且至少为 1。若 $B_0$ 固定，$E$ 与 $K$ 无关。

### 3.2　正小根差时的无条件估计

给定 $\sigma,\beta\ge0$，$\sigma+\beta<1/4$，以及固定常数 $C_2,C_3\ge1$。考虑同时满足
\[
 1\le G_k\le Z=C_2 X^\sigma,\qquad
 \max_{k^2<i<(k+1)^2}|w_m(i)-w_b(i)|\le B_0=C_3 X^\beta
\]
的 $k$。对任意 $\sigma+\beta<\alpha<1/4$，除 (17) 的例外外都有 (18)。固定 $g=G_k$ 时，
\[
 2gr+g^2\equiv e_k\pmod P.
\]
令 $q_g=\gcd(2g,P)$。可能的 $e_k$ 落在模 $q_g$ 的一个剩余类内，个数至多 $1+2E/q_g$。每一个对应至多 $q_g$ 个模 $P$ 的 $r$。由 $r$ 的单射性及 $r$ 的取值范围长度至多 $DK+1$，这给出总数
\[
 \ll (1+K/P)\sum_{1\le g\le Z}(E+q_g)
 \ll (1+K/P)Z(E+\log(2Z)).
\]
末式按 $g$ 中 2 的幂分组即可。取 $\alpha=1/6+(\sigma+\beta)/3$，再把对数因子吸收到任意小的 $\eta>0$ 中，连同 (17) 得
\[
 \boxed{\quad \#\{k\text{ 同时满足上述两式}\}
 \ll K(\log K)^{-1/6+2(\sigma+\beta)/3+\eta}.\quad} \tag{19}
\]
这证明了 (1)，且允许根差上界随 $K$ 增长。所有用于找出大差异的请求都可取在 $k^2+j^2$，其中 $1\le j\le J$，不必读完整块。若关心累计差，直接用
\[
 \max_{k^2\le n<(k+1)^2}|\Delta(n)|
 \ \ge\ \tfrac12\max_{k^2<i<(k+1)^2}|w_m(i)-w_b(i)|.
\]
对应有限引理 **discrepancy_cap**。

### 3.3　当累计差有界时，两根的增量和整除性

可进一步证明，若 $|\Delta(n)|$ 有界，则对每个 $0<\epsilon<1/6$，
\[
 \boxed{\quad
 \sup_{N\ge1}\sum_{k=N}^{N+K-1}|G_{k+1}-G_k|\ll_{m,b,\epsilon}
       K(\log K)^{-1/6+\epsilon}.\quad} \tag{20}
\]
并且在任意 $[N,N+K)$ 除 $O_{m,b,\epsilon}(K(\log K)^{-1/6+\epsilon})$ 个 $k$ 以外，$G_k$ 都被同一个不小于 $(\log K)^{1/6-\epsilon}$ 的 2 的幂整除。隐常数允许依赖于这对种子的累计差上界。即使 $\Delta$ 不恒定，结论仍适用。

**证明。** 令 $\alpha=1/6$，每步的差至多 $2\sup|\Delta|$，故 (18) 中的 $E$ 可以固定。在一个固定长度 $l+1$ 的连续好块窗口内写
\[
 r_i=R_b(k+i)=r+A_i,\quad s_i=R_m(k+i)=s+B_i,\qquad
 s_i^2-r_i^2\equiv e_i\pmod P.
\]
本节 $A_i,B_i$ 只表示两根从窗口起点起的增量，$|e_i|\le E$。记 $a=A_1,b'=B_1$，$1\le a,b'\le D$，$c=e_1-e_0+a^2-b'^2$。前两式相减得
\[
 2b's-2ar\equiv c\pmod P. \tag{21}
\]

若窗口内某一步 $(u,v)=(r_{i+1}-r_i,s_{i+1}-s_i)$ 满足 $b'u-va\ne0$，同样有 $2vs-2ur\equiv d\bmod P$，其中
$d=e_{i+1}-e_i+u^2-v^2-2vB_i+2uA_i$。消去 $s$ 得
\[
 2(b'u-va)r+b'd-vc\equiv0\pmod P .
\]
系数非零且有界，常数项也只取有界多个整数。因此这样的 $r$ 只占 $O_{D,E,l}(1)$ 个模 $P$ 的类。对应 **adjacent_residues**、**independent_steps**。

否则各步都成比例，$aB_i=b'A_i$。从起点与第 $i$ 点的同余式消去 $s$ 得
\[
 a^2(e_i-e_0)\equiv a A_i c+(b'^2-a^2) A_i^2\pmod P .
\]
见 **proportional_steps**。若 $a\ne b'$，取 $l$ 充分大但固定，使 $l^2> D^2(4E+2D^2)l+2D^2E$。因 $l\le A_l\le Dl$，右边在 $i=l$ 时的绝对值必超过 $2D^2E$。两边又都是有界整数，大 $K$ 时同余只能是相等，矛盾。

故 $a=b'$。若 $c\ne0$，由 $2a(s-r)\equiv c$ 与 $s^2-r^2\equiv e_0$ 有
$4acr+c^2-4a^2e_0\equiv0\bmod P$。又只可能占有界多个剩余类。见 **quadratic_obstruction**。余下情况是 $a=b'$ 且 $c=0$，由 (21) 得 $P\mid 2aG_k$，对应 **equal_advance_lock**。取 $q=P/2^{1+\lfloor\log_2 D\rfloor}$，大 $K$ 时 $q$ 为整数，$q\mid G_k$ 且 $G_{k+1}=G_k$。

含有不稀疏块的窗口数至多是 (17) 的 $l+1$ 倍。其余例外由单射性只占 $O_{D,E,l,b}(K/P+1)$ 个。因 $P\asymp X^{1/6}/(\log X)^{1/4}$，所述整除性成立。每步 $|G_{k+1}-G_k|\le D$，在该窗口求和得 (20)。证明还适用于只假设单次 $|w_m(i)-w_b(i)|$ 一致有界的情形。

若没有相遇，(20) 及整除性同时要求几乎所有 $G_k$ 都很大且变化稀少。允许存在稀疏的过渡区间，因此这还没有导出矛盾。

## 4　固定种子本身的上下界和剩余问题

对每个固定 $m\ge2$，已有结果还可给出
\[
 \sqrt n\,(\log n)^{1/2-\epsilon}\ll_{m,\epsilon} W_m(n)\ll_m n
 \qquad(0<\epsilon<1/2).
\]
上界由 $C_{m,k}=O_m(k)$。下界用[上次第 4 节](A159629Markers.md)的实际根计数。取 $1/4-\epsilon/2<\alpha<1/4$ 和 $J=\lfloor(\log K)^\alpha\rfloor$。至少 $\gg_m K/\log\log K$ 个 $k\le K$ 满足输入输出前缀稀疏，并在 $j_0\ll(\log\log K)^2=o(J)$ 已有错位。该文第 3 节对每一块给出 $W$ 增量 $\sim(13/8)J^2/\log_4 J$，对这样选取的块一致。各前缀不重叠，故
$W_m((K+1)^2)\gg_m K(\log K)^{2\alpha}/(\log\log K)^2$。取 $K=\lfloor\sqrt n\rfloor-1$ 即得。

**到原猜想还差什么。** 对于 $m>2,b=2$，(19) 无条件排除了正小根差和小等待差经常同时发生。(20) 对有界累计差给出了进一步的必要条件。要沿这条路线反驳[原命题](https://lefttosolve.com/p/oeis-a159629/agent.txt)，仍需保证某一个固定 $m$ 的正小根差有正上 Banach 密度，或以其他方式保证等待差不最终恒定。要证明原命题，可尝试同时证明每个固定种子的累计差有界和有界根差具有正上 Banach 密度。这两件事都尚未证明。对 $W_m$ 的渐近量级，(7) 仍需要控制整块的两平方等待，本文检查的前缀只有多对数长度。

**核查范围。** [Lean 源码](A159629Control.lean)只导入题目模块，包含前一版证明，新增内容从 rootGap 开始。[审计入口](ControlAudit.lean)对新增的 29 个有限引理逐一检查，[公理记录](ControlAudit.log)只出现 propext、Classical.choice、Quot.sound。第 2、3 节的渐近推理、解析数论和有限数组递推没有在 Lean 中形式化。没有把任何较弱结论提交为题目的完整证明。
