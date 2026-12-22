# Binary reverse histories for A177356

**Informal proof.** This strengthens the uniform support exponent in §7 of [Henry He, *Strict half-entropy and sparse reachability for the binary rumor sequence*](https://doi.org/10.5281/zenodo.25295580). It leaves the eventual-zero problem open.

For every integer $S$ and every $h\ge1$, write
\[
 F_{S,h}(c)=\sum_{j=0}^{h-1}2^j(S-j)c_j,\qquad c_j\in\{0,1\}.
\]
The proportion of residues modulo $2^h$ represented by $F_{S,h}$ is
\[
 \boxed{\rho(S,h)\ll
 \left(\frac{\log(2+h)}h\right)^{1745/6817}.}
\]
The exponent is approximately $0.25598$, improving $43/171\approx0.25146$. Constants in this argument are large. The martingale and the truncation potential below are He's. The main change is to show that a nonflat histogram must have substantial total deviation using a bound on the number of nonzero binary digits.

Write $p(a)$ for the number of ones in a nonnegative integer $a$, and $v(a)=v_2(a)$ with $v(0)=+\infty$. Take $\log$ to base two.

## Two bounds on the levels

For a block of $k$ weights $w_j=2^j(S-j)$, the level of a weight is $j+v(S-j)$. Let $d$ count the levels $0,\ldots,k-1$ that are absent. Uniformly in $S$,
\[
 d\ge (349/1024)k-O(1). \tag{1}
\]
For any $i\ge1$ define
\[
 L_i=\sum_{\substack{0\le j<i\\v(S-j)<\infty}}2^{j+v(S-j)}.
\]
If $s,e$ lie in $[0,2^i)$ and $e\equiv s+L_i\bmod 2^i$, then
\[
 p(s)+5p(e)\ge(397/1024)i-O(1). \tag{2}
\]

Here is the small periodic computation common to both bounds. Keep only $v(S-j)<10$ and extend the pattern to all integer $j$. The multiplicities $a_t$ of levels $t$ are periodic with period $K=1024$. They are a translate of the pattern at $S=0$. Over a period there are 1023 weights and 674 distinct occupied levels. Put
\[
 P=\sum_{t=0}^{K-1}a_t2^t,\qquad
 C=(-P)\bmod (2^K-1).
\]
The $K$-bit word $C$ has 398 ones and its longest cyclic run of ones has length five. Translation rotates $C$. All these integer computations are reproduced by the accompanying [Python script](support_check.py).

The omitted positions account for at most $k/K+1$ additional levels in a block of $k$ weights. This gives (1) since $1024-674-1=349$.

For (2), put $A=\sum_{t<i,\ t\ge0} a_t2^t$ and let $T$ be the lowest $i$ bits of the infinite repetition of $C$ starting at the least significant bit. Since $C+P=c(2^K-1)$ with $c$ a bounded integer, $A+T\equiv-c\bmod 2^i$. We have $L_i\equiv A-U+V\bmod 2^i$. Here $U$ removes contributions from $-9\le j<0$, so $p(U)\le9$, and $V$ restores the omitted positions, giving $p(V)\le i/K+1$. Consequently
\[
 s+V\equiv T+e+c+U\bmod 2^i.
\]
Adding an integer $r\ge0$ to $T$, then keeping the low $i$ bits, can erase at most $5p(r)$ original ones. Each affected run of ones needs a set bit of $r$ in that run or immediately below it. Without such a bit the zero below the run stops any incoming carry. These extended runs are disjoint. Applying this with $r=e+c+U$ gives (2), using $p(T)\ge398i/K-O(1)$ and subadditivity of $p$.

## Nonflat histograms

For an arbitrary multiset $X$ of $m>0$ integers, consider the histogram of
\[
 x+\sum_{j<k} w_j c_j\bmod 2^k,\qquad x\in X.
\]
If flat, $2^d\mid m$ as in He's flatness lemma. Indeed at a missing level $i$ evaluate the generating polynomial at a primitive $2^{i+1}$-st root of unity. No weight factor vanishes, so the polynomial for $X$ is divisible by $1+z^{2^i}$. Clear negative exponents by a monomial. The distinct cyclotomic factors multiply, and evaluation at one gives the assertion.

Suppose instead there is imbalance at level $i<k$. This means the projected counts modulo $2^{i+1}$ differ in at least one pair $a,a+2^i$. Every nonconstant histogram has such a level, since equal splitting at all levels implies flatness. Write $D=2^i$ and work in
\[
 R=\mathbb Z[z]/(1+z^D),\qquad
 Y=\left(\sum_{x\in X}z^x\right)\prod_{j<k}(1+z^{w_j}).
\]
Negative powers are legitimate since $z^{2D}=1$. The coefficients of $Y$ in degrees $0,\ldots,D-1$ are exactly the pair differences. In particular $Y\ne0$.

We use the following elementary facts about the ramified valuation $u$ at $1-z$. For a nonzero polynomial $G$ represented in these degrees, let $q$ be the minimum 2-adic valuation of its coefficients. Write $s_G$ for the order of vanishing of $2^{-q}G\bmod 2$ at 1, so $0\le s_G<D$. Then
\[
 u(G)=qD+s_G,\qquad u(GH)=u(G)+u(H),
 \qquad \|G\|_1\ge 2^{p(s_G)}. \tag{3}
\]
For multiplicativity put $\pi=1-z$. Expanding in the $\pi$ basis gives the same minimum $q$ by the integral change of basis. The unique term of lowest weight, giving $2$ weight $D$ and $\pi$ weight one, has weight $qD+s_G$. In the reduction of $\pi^D$ via $(1-\pi)^D+1=0$, the constant term is $\pm2$ and all other coefficients are even. Reduction preserves the leading term's weight with a unique contribution, and no higher term can lower its weight. This proves multiplicativity.

For the last bound in (3), a binary polynomial of degree below $D$ with exact order $s$ at one has at least $2^{p(s)}$ nonzero coefficients. Induct on $i$, splitting into $A+z^{D/2}B$. If $s<D/2$, then $A+B$ has the same order and at most the original number of nonzero coefficients. Otherwise $A=B$ and the order of $B$ is $s-D/2$. This doubles the inductive bound. The base $D=1$ is immediate.

For a weight of valuation $a<i$, the factor $1+z^{w_j}$ has valuation $2^a$ by reducing modulo two. If $a>i$ the factor equals two. Equality $a=i$ is impossible at an unbalanced level. Thus, writing $G=\sum_{x\in X}z^x$ in $R$,
\[
 s_Y\equiv s_G+L_i\bmod 2^i.
\]
By (3), $p(s_G)\le\log m$. Using (2) and (3) gives
\[
 \|Y\|_1\gg 2^{397i/5120}\,m^{-1/5}. \tag{4}
\]
The same bound holds trivially when $i=0$. At depth $k$ the mean absolute deviation is at least $\|Y\|_1/2^k$. To see this, each pair difference at level $i$ is an alternating sum of full bin counts, and subtracting $m$ from every bin leaves it unchanged. The pairs partition the $2^k$ bins. Now each factor with $j\ge i+1$ equals two in $R$. Thus
\[
 Y=2^{k-i-1}Y_0,\qquad Y_0=G\prod_{0\le j\le i}(1+z^{w_j})\ne0.
\]
The removed factors have valuation a multiple of $D$, so $s_{Y_0}=s_Y$. Apply (3) and (4) to $Y_0$ to bound the mean absolute deviation below by
\[
 \frac{\|Y_0\|_1}{2^{i+1}}\gg 2^{-4723i/5120}m^{-1/5}.
\]
The histogram has mean $m$, so the mean deficit below $m$ is half the mean absolute deviation. Using $i<k$, this is
\[
 \gg 2^{-4723k/5120}m^{-1/5}. \tag{5}
\]

## Martingale summation

For a uniform residue $R_0\bmod 2^{h+K'}$, let $M_j$ count the words of length $j$ with $F_{S,j}\equiv R_0\bmod 2^j$ for $0\le j\le h+K'$. These counts are a nonnegative mean-one martingale as the low bits of $R_0$ are revealed. The two child counts sum to twice the parent count. Zero is absorbing.

Conditional on a prefix with $M_j=m$, the histogram of descendant counts after $k$ further bits is precisely the histogram considered above, with $S$ replaced by $S-j$. The offsets $X$ are the quotients obtained by subtracting the known low residue from the $m$ compatible word prices and dividing by $2^j$.

Choose $k_m=(1024/349)v(m)+O(1)$, rounding upwards and adding a fixed constant so that (1) forces $d>v(m)$. For an integer threshold $B\ge2$, take $K'=\max_{1\le m<B} k_m$. The histogram at depth $k_m$ cannot be flat. For fixed $m$, $a_j=\mathbb E\min(M_j,m)$ is nonincreasing by concavity. By (5),
\[
 a_j-a_{j+k_m}\gg 2^{-4723k_m/5120}m^{-1/5}\Pr(M_j=m).
\]
Summation over $j<h$ telescopes to an upper bound $k_m$ on the left. Therefore
\[
 \begin{aligned}
 h\rho(S,h)&\le \sum_{j<h}\Pr(M_j>0)\\
 &\ll h/B+\sum_{1\le m<B} k_m 2^{4723k_m/5120}m^{1/5}\\
 &\ll h/B+B^{1/5+4723/1745}\log(2B).
 \end{aligned}
\]
The last step groups integers by $v(m)=v$ and uses at most $B/2^v$ choices in each group. Balancing gives the displayed theorem.

This is a sparsity bound over formal inverse images. It does not force any particular orbit to enter a small state. In particular the obstacle described in §8 of He's preprint remains.
