# A177356 | How many offsets reach a given state quickly?

For fixed integers $b\ge 2$ and $x\ge 1$, let $\tau(n)$ be the first index of zero starting at $x$ with offset $n$. Allow $\tau(n)=\infty$. The [OEIS conjecture](https://oeis.org/A177356) asks whether $\tau(n)$ is always finite.

**Status.** The conjecture is unresolved here. The Lean file proves finite upper bounds on the count of early zeros and on returns to a given state. The analysis below gives two consequences.

- For fixed $b$ and positive seed $x$, the fraction of offsets $n$ in $[N,2N]$ that hit zero by $3.001\log_b N$ tends to zero.
- Along any one trajectory, a fixed positive state occurs at most $(1/3.001+o(1))N/\log_b N$ times in that row interval. The same estimate holds for visits to a fixed rational line inside the allowed range after the first update.

The coefficient 3.001 uses a separate argument on paper. The simpler estimate with every coefficient below 3 follows directly from the finite bound in Lean.

**First consequence.** For each $0<\varepsilon<3$, the proportion of $n\in[N,2N]$ with
$$
\tau(n)\le (3-\varepsilon)\log_b N
$$
tends to zero. In particular, this applies to the sequence tabulated by OEIS with $b=2$, $x=1$. This is a lower bound on typical hitting times. It permits both finite and infinite hitting times.

## Precise finite estimate

Let $x<N$, $p\ge0$, $T=b^p x-y>0$, and $N>0$. For any integers $Q\ge T/N$, $H\ge1$, $u\ge0$, put $C=2^u$. For integer $y\ge0$, the number $K$ of offsets $n\in[N,2N]$ at which the state at time $p$ equals $y$ satisfies
$$
K \le (p+1)\left(1+\left\lfloor\frac{N}{H}\right\rfloor+
\left\lfloor\frac{(p+1)Q}{C}\right\rfloor+H(u+2)C\right). \tag{1}
$$

## Argument

For a successful offset $n$, concatenate the $p$ quotient digits from
$$
X_0=x,\qquad bX_{i-1}=(n+i)d_i+X_i,\qquad 0\le X_i<n+i.
$$
Write $A=\sum_{i=1}^p b^{p-i}d_i$ and
$$
W(A)=\sum_{j=1}^{p}b^j\lfloor A/b^j\rfloor .
$$
Each digit is less than $b$ since $x<n$. Summing the recursion gives
$$
(n+p)A=T+W(A).
$$
Indeed the digit at place $j$ from the right, starting at place zero, contributes to exactly $j$ summands of $W$. The function $W$ is increasing in the weak sense and $0\le W(A)\le pA$. Thus $1\le A\le T/n$.

Keep the first successful offset and then every $(p+1)$st one in sorted order. This costs at most a factor of $p+1$. Consecutive retained offsets $n,n+r$ satisfy $r>p$. Their codes $A,B$ satisfy $A>B$, since $(n+r)B\le T\le(n+p)A$.

Write $d=A-B$ and $e=W(A)-W(B)$. Subtraction gives
$$
(n+p)d=rB+e. \tag{2}
$$
The gaps $r$ sum to at most $N$. The quantities $d+e$ telescope to at most $(p+1)Q$. At most $\lfloor N/H\rfloor$ pairs have $r\ge H$, and at most $\lfloor(p+1)Q/C\rfloor$ have $d+e\ge C$.

For the remaining pairs, fix $r,d$. Compare (2) at the first such pair and at any later pair beginning at $n'$. Since the later code $B'$ is smaller,
$$
(n'-n)d=r(B'-B)+e'-e\le e'\le C.
$$
So there are at most $1+\lfloor C/d\rfloor$ choices for this pair of gaps. Summing over $d=1,\ldots,2^u$ gives at most $(u+2)C$ by splitting the denominators at powers of two. There are at most $H$ possible $r$. Adding the initial retained row proves (1), with the empty case immediate.

### Why repeated gaps matter

In base 4 with seed 42,382,369 and $p=10$, all four offsets below reach 1,035,476. Both pairs have $(r,d)=(3718,23)$. The weight drop changes from 56 to 349,556. This example verifies the need to allow a key to occur more than once among separated solutions.

| Offset | Code $A$ | Weight $W(A)$ |
|---:|---:|---:|
| 84,756,652 | 524,338 | 4,718,688 |
| 84,760,370 | 524,315 | 4,718,632 |
| 84,764,250 | 524,291 | 4,718,592 |
| 84,767,968 | 524,268 | 4,369,036 |

## Passing to the limit

Let $\eta=\min(\varepsilon,1)$ and $p=\lfloor(3-\eta)\log_b N\rfloor$. Since zero is absorbing, it suffices to count offsets with $X_p=0$. Use
$$
Q=\lceil xN^{2-\eta}\rceil,\qquad H=\lceil N^{\eta/3}\rceil,\qquad
N^{1-2\eta/3}\le C<2N^{1-2\eta/3}
$$
with $C$ a power of two. Equation (1) gives
$$
K=O_{b,x}\left(N^{1-\eta/3}(1+\log N)^2\right)=o(N).
$$
The limit argument is on paper. It does not give the missing upper bound on the time to zero for an individual offset.

## Visits on one trajectory

Fix a positive integer $x<N$ and consider any trajectory, even one launched substantially earlier. Use the physical row $m=n+i$ at time $i$. Count rows $m\in[N,2N]$ carrying the state $x$. For $b^p x\le NQ$, let $K_*$ denote the right side of (1). The number of visits satisfies
$$
V_x(N)\le 1+\left\lfloor\frac{N}{p+1}\right\rfloor + pK_*. \tag{3}
$$
Indeed, a visit with another visit $h$ rows later, $1\le h\le p$, gives an offset $m$ with $X_h=x$ when restarted at $x$. Apply (1) to that endpoint at time $h$ and use the larger bound at time $p$. Sum over $h$. All remaining visits have consecutive gaps at least $p+1$.

Using the parameters in the preceding section gives
$$
\limsup_{N\to\infty}\frac{V_x(N)\log_b N}{N}\le\frac{1}{3-\eta}.
$$
Letting $\eta$ decrease to zero gives $1/3$. The next section strengthens this number slightly.

## A longer deadline by counting pairs

**Verification status.** This section is a mathematical argument on paper. The Lean file verifies (1) under the displayed assumption $T\le NQ$, its specialization to early zeros, and (3).

Write $\delta=1/1000$. We show that for $p=O(\log N)$ and
$$
N^{3-\delta}\le T=b^p x-y\le c N^{3+\delta}, \tag{4}
$$
the number of offsets with the prescribed endpoint is $O(N^{1-\delta}(1+\log N)^2)$. The constants may depend on the fixed base, $c$, and the constant in the estimate for $p$. All estimates below are for sufficiently large $N$.

This implies that for fixed $b,x$ with $x>0$, a proportion tending to one of offsets in $[N,2N]$ have
$$
\tau(n)>\lfloor 3.001\log_b N\rfloor.
$$
Take $p$ equal to this deadline and $y=0$. This gives (4) for large $N$ because $b^p x\ge (x/b)N^{3+\delta}$. For returns to $x$ use the same deadline and split the times $h\le p$ according to whether $T=b^h x-x$ exceeds $N^{3-\delta}$. In the lower range (1) with $Q=\lceil N^{2-\delta}\rceil$ gives $O(N^{1-\delta/3}(1+\log N)^2)$, by the choices of $H,C$ above. In the upper range apply (4) with $c=x$. Summing over the $O(\log N)$ times contributes $o(N/\log N)$. The spacing argument of (3) now gives
$$
\limsup_{N\to\infty}\frac{V_x(N)\log_b N}{N}\le\frac{1}{3.001}.
$$

### 1. Remove large changes

Keep every $(p+1)$st success as in the proof of (1). The retained codes $A$ are strictly decreasing and bounded by $T/N\ll N^{2+\delta}$. Set
$$
L=\lfloor N^{1/4}\rfloor,\quad R=\lfloor N^\delta\rfloor,\quad
D=b^s\asymp N^{1-2\delta},\quad B=b^t\asymp N^{1+5\delta},\quad J=B/D.
$$
Take each power of $b$ by rounding its exponent down. We have $s<t$ and $J\asymp N^{7\delta}$. Under (4) we may assume $p\ge t$ since $x<N$ and $y\ge0$. Define
$$
F(A)= W(A)-sA
= -\sum_{i=1}^s (A\bmod b^i)+\sum_{i=s+1}^p b^i\lfloor A/b^i\rfloor.
$$
The exact equation becomes $(n+p-s)A=T+F(A)$. Across the ordered retained rows the total variation of $F$ is at most the sum of the variations of $W$ and $sA$, hence $O(N^{2+\delta}\log N)$.

Partition $[N,2N]$ into consecutive blocks of length $L$, allowing a shorter last block. Discard blocks in which the variation along the retained rows exceeds $L N^{1+2\delta}$. This removes at most $O(N^{1-\delta}\log N)$ rows. In each remaining block pair each retained row with the next retained row in the block. This misses at most $O(N/L+1)$ last rows. Pairs with gap exceeding $R$ number at most $N/R$. Also discard a pair if its two codes have different quotients upon division by $B$. Since the codes decrease, this happens at most $O(N^{2+\delta}/B)=O(N^{1-4\delta})$ times.

### 2. Two phases in a block

Anchor a nonempty remaining block at its first retained row $n_0$. Write $M=n_0+p-s$ and use $A_j$ for the code at a retained row $n_0+j$, $0\le j<L$. Write $F_j=F(A_j)$. Then
$$
A_j=A_0-\frac{A_0}{M}j+\frac{A_0}{M^2}j^2+\frac{F_j-F_0}{M}+O(N^{-1/5}). \tag{5}
$$
To see this, divide $MA_0+F_j-F_0$ by $M+j$ and expand. The omitted terms are bounded by $O(A_0L^3/N^3 + L^2 N^{-1+2\delta})$. In particular $|A_j-(A_0-j A_0/M)|\ll N^{0.51}$.

Put $\alpha=-A_0/(MB)$, $\beta=A_0/B$, and $\gamma_r=2rA_0/M^2$ for $1\le r\le R$. All fractional parts below are taken on the unit circle. Except when $\{\beta+j\alpha\}$ is within $O(N^{0.51}/B)$ of a boundary $k/J$, its cell in the uniform partition into $J$ intervals identifies $\lfloor (A_j\bmod B)/D\rfloor$.

Fix a gap $r$ and consider pairs $j,j+r$ retained in step 1. Remove those for which either phase lies near a boundary as above. The two cell indices are determined by $\{\beta+j\alpha\}$ using the original partition and its translate by $-r\alpha$. Their common refinement has at most $2J$ arcs, each of length at most $1/J$. Within each such arc,
$$
F_j-F_{j+r}=E+O(D)
$$
for a single constant $E$ depending on the arc, block and $r$. Indeed the terms with $i\ge t$ cancel because the high quotients agree. For $s<i<t$ the difference of floors depends only on the two cells. The sum of the absolute values of the low remainders for $i\le s$ is $O_b(D)$.

Subtract (5) at $j$ and $j+r$. Integrality of $A_j-A_{j+r}$ gives
$$
\left\|j\gamma_r-\left(\frac{rA_0}{M}-\frac{r^2 A_0}{M^2}+\frac{E}{M}\right)\right\|_{\mathbb R/\mathbb Z}
\ll N^{-2\delta}. \tag{6}
$$
Thus for each gap it suffices to count the phases $(\{\beta+j\alpha\},\{j\gamma_r\})$ in $O(J)$ rectangles of side lengths $O(1/J)$ and $O(N^{-2\delta})$. The removed boundary cases, including the translated boundaries, are covered by $O(J)$ vertical strips of width $O(N^{-2\delta}/J)$ since $N^{0.51}/B=o(N^{-2\delta}/J)$.

### 3. Few blocks have a resonance

We may discard $O(N^{1-\delta})$ more rows so that for all remaining blocks, all $1\le r\le R$ and all integers $l,k$ with $0<\max(|l|,|k|)\le N^{10\delta}$,
$$
\|l\alpha+k\gamma_r\|_{\mathbb R/\mathbb Z}\ge N^{-1/8}. \tag{7}
$$
Here are the details. From the exact equation,
$A_0=T/M+O(N^{1+\delta}\log N)$ since $|F_0|\le (p+s) A_0$. Substituting $T/M$ for $A_0$ in (7) changes the expression by $o(N^{-1/8})$ uniformly over the indicated frequencies. A failure therefore implies
$$
\left|-\frac{lT}{B M^2}+\frac{2krT}{M^3}-v\right|\le 2N^{-1/8}
$$
for an integer $|v|\ll N^{12\delta}$. Multiply by $z^3$ where $z=M/N\in[1,3]$. The polynomial
$$
P(z)=-\frac{lT}{B N^2}z+\frac{2krT}{N^3}-vz^3
$$
has a coefficient of absolute value at least a constant times $N^{-6\delta}$, since $l,k$ are not both zero. The sublevel set $|P(z)|\le54 N^{-1/8}$ is a bounded number of intervals of total length $O(N^{-(1/8-6\delta)/3})$. In fact the endpoints come from two polynomials of degree at most three or the endpoints of $[1,3]$. On any component of positive length $w$, interpolation at four equally spaced points bounds every coefficient by $O(N^{-1/8}w^{-3})$. A constant nonzero polynomial of the indicated size has empty sublevel set for large $N$.

There are $O(N^{33\delta})$ choices of $r,l,k,v$. Each interval of length $w$ in $z$ costs at most $O(Nw+L)$ rows, including the entire block containing each offending anchor. The total is
$$
O\left(N^{33\delta}\left(N^{1-(1/8-6\delta)/3}+L\right)\right)=O(N^{1-\delta}).
$$

### 4. Count the pairs

On a block satisfying (7) the number of indices $0\le j<L$ whose two phases fall in an axis-parallel rectangle of side lengths $w_1,w_2$ is
$$
O(Lw_1w_2+N^{1/8})
$$
for $N^{-10\delta}\le w_i\le1$. To verify this, center at the rectangle and use the product of the two functions
$$
\left|\frac1d\sum_{h=0}^{d-1}\exp(2\pi i h z)\right|^2,
\qquad d=\max(1,\lfloor 1/(2w_i)\rfloor).
$$
Each function is bounded below by a positive constant on its centered interval, has sum of absolute Fourier coefficients one, and has constant term $1/d=O(w_i)$. Every nonconstant mode sums to $O(N^{1/8})$ by the geometric sum and (7). This also covers vertical strips by taking $w_2=1$.

Enlarge shorter arcs as necessary to the indicated box sizes in step 2. The smallest scale used is comparable to $N^{-2\delta}/J\asymp N^{-9\delta}$. For a fixed $r$, (6) and the strips together account for at most
$$
O(LN^{-2\delta}+J N^{1/8})
$$
pairs per block. Summing over the $R$ gaps and $O(N/L)$ blocks gives $O(N^{1-\delta})$ pairs. Add the discarded rows from steps 1 and 3, then restore the factor $p+1$ from thinning. This proves the estimate under (4).

## Extension to a fixed rational line

The same bound on visits holds if the target at physical row $m$ is $f(m)=(am+c)/q$, with fixed integers $a,c,q$, $q>0$, counting only $0<f(m)<m$ and normalized states. This extension is on paper. Here are the details needed to handle changes of sign and the short initial segment.

We can assume $0\le a\le q$ and $f(m)$ integral and strictly inside the interval for arbitrarily large rows, since otherwise the result is immediate. Set $(a_0,c_0)=(a,c)$. Define
$$
c_{j+1}=b(c_j-a_j),\qquad a_{j+1}\equiv ba_j\pmod q,
$$
using the representative in $[0,q)$ if $c_{j+1}\ge0$ and in $(0,q]$ otherwise. At any row $m$ with $f(m)$ integral we have $q\mid a_j(m+j)+c_j$ for all $j$ by induction. As long as $|c_j|<N$ for all indices through $K$, a launch at $f(m)$ for $m\in[N,2N]$ has
$$
q X_j=a_j(m+j)+c_j\qquad(0\le j\le K).
$$
The right side has the correct residue modulo $q(m+j)$ and belongs to $[0,q(m+j))$. Since $|c_j|=O_{b,q,c}(b^j)$ we may take $K=\lfloor\log_b N\rfloor-C_0$ for a sufficiently large fixed integer $C_0$ and large $N$.

For every initial row with integral target this construction uses the same coefficients. The reference sequence either reaches $(0,0)$ or has $|c_j|\asymp b^j$ for large $j$. Indeed if $c_j<0$ or $c_j>2q$ then subsequent magnitudes have this growth by the recurrence. On a bounded track, reaching $a_j=0$ forces $c_j=0$ since it is nonnegative and would otherwise grow by a factor of $b$ forever. Reaching $a_j=q$ forces a negative intercept. If all $a_j$ stay interior, their deterministic orbit eventually cycles. For a point $a_i$ on that cycle, with $g=\gcd(a_i,q)$, the period $s$ is at most $q/g-1$ since all subsequent slopes are positive multiples of $g$ below $q$. Boundedness forces $c_{i+s}=c_i$ since an intercept difference over such a cycle grows by a factor of $b$ at each step. The divisibility at both rows gives $q\mid s a_i$, contradicting the period bound.

By increasing $C_0$ arrange $|c_j|<N/2$ through $K$. A return to the same line at a time $1\le p\le K$ requires $a_p=a$ and $c_p=c$ by integrality of the slope coefficients and $|c_p-c|<N$. This would make the reference sequence periodic from the start, which is impossible for a positive normalized launch by the preceding classification. If the reference reaches zero, all later returns to positive states are excluded as well.

In the remaining case $|c_K|\asymp N$. For $K<p\le 3.001\log_b N$ let $h=p-K$, and let $A$ be the **last** $h$ quotient digits as an integer. Use $W_h$ with $h$ terms. A return to $f(m+p)$ implies
$$
(m+p)(qA+a-b^h a_K)=T_0+qW_h(A),\qquad T_0=b^h(c_K-h a_K)-c.
$$
Thus $|T_0|\asymp Nb^h\asymp b^p$. With $\sigma=\operatorname{sign}(T_0)$ set
$$
U=\sigma(qA+a-b^h a_K),\qquad F=\sigma q W_h(A),\qquad T=|T_0|.
$$
We have $(m+p)U=T+F$, $|F|\le qp b^h$, and $U\asymp b^h$ uniformly. The function $F$ is nondecreasing in $U$ for either sign. Upon keeping every $\lceil C_1(p+1)\rceil$th matching row, for a sufficiently large fixed constant $C_1$, the $U$ strictly decrease. Indeed if a later value $U'$ were at least $U$, subtracting the equations would give $rU\le 2qp b^h$ for the row gap $r$.

For $T\le N^{3-\delta}$ use (2) with $U,F$ in place of $A,W$. The total variation of $U$ plus that of $F$ is $O((p+1)T/N)$, which gives $O(N^{1-\delta/3}(1+\log N)^2)$ returns with the same choices of $H,C$. For larger $T$ the proof of (4) applies with these changes.

1. Use $F-sU$ in place of the correction in (5), and $U$ in place of the code in that expansion. The new correction is $\sigma q(W_h(A)-sA)$ plus a row-independent constant, with magnitude and total variation $O(p b^h)$. Here $h\ge t$ for large $N$. Count changes of $\lfloor A/B\rfloor$ as before since $A$ is monotone in either direction and $A<b^h$.
2. The cells still track $A$, so use $\alpha=-\sigma U_0/(qMB)$, $\beta=A_0/B$, and $\gamma_r=2rU_0/M^2$. In (6) the middle contribution is multiplied by $\sigma q$. The first coefficient of the polynomial in step 3 picks up $\sigma/q$, a fixed nonzero factor in absolute value. All exponent estimates persist.

Summing over the times and applying the spacing argument proves the claimed extension. The constants depend on the line. There is no uniform covering of all positive states by a fixed finite set of these lines.

## Checking the results

[RumorOffsets.lean](RumorOffsets.lean) imports only the official statement module. In its configured Lean 4.33.1 environment run `lake env lean -DautoImplicit=false RumorOffsets.lean`. The checked theorems `count_offsets`, `early_zeros` and `visits` use only `propext`, `Classical.choice` and `Quot.sound`. The axiom audit is in [verification.txt](verification.txt). No claim of a proof of `OMA.solution` or `OMA.disproof` is made.

[verify.py](verify.py) checks the digit and gap identities by direct iteration, reproduces the four offsets above, and counts early zeros for several binary intervals. Run it with Python 3.10 or newer. Its checks are examples.

## Scope and prior work

The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a177356.lean) uses natural seeds. Replacing an arbitrary integer seed by its least nonnegative residue modulo $n+1$ leaves the entire trajectory from time one unchanged. Conversely natural seeds are among the integer seeds. The counting theorem uses normalized starts $x<n$, automatic for a fixed $x$ and sufficiently large $N$.

The weighted-digit representation is related to [Dearden, Iiams and Metzger (2011)](https://cs.uwaterloo.ca/journals/JIS/VOL14/Dearden/dearden3r.html). The [Left to Solve notes](https://lefttosolve.com/p/oeis-a177356/agent.txt) also use weighted digit sums. Here the count varies the offset while keeping the seed and endpoint fixed.
