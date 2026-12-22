# Sparse rows for fixed rational affine targets in every base

This is an informal partial result on [A177356](https://oeis.org/A177356). The binary support argument and the binary results for zero and one are due to [Henry He, §§7–8](https://doi.org/10.5281/zenodo.25295580). We extend the argument to composite bases and rational affine targets. In particular the count is uniform over **all incoming orbits** at once.

Write $X_{m+1}=bX_m\bmod(m+1)$, with $b\ge2$ and $0\le X_m<m$ on the rows used. Any integer launch enters this range after one step. Fix a prime $p\mid b$ and put
\[
\gamma=\frac{p^2\log_p b}{p-1},\qquad \eta=\frac1{1+\gamma}.
\]

**Theorem.** Fix a rational affine function $f(M)$. In any interval of $N$ consecutive positive rows, the number of rows $M$ for which some orbit arrives at $X_M=f(M)$ after at least $\lfloor\log_b N\rfloor$ steps from a state in range is
\[
O_{b,f}\!\left(N\left(\frac{\log\log N}{\log N}\right)^\eta\right)
\qquad(N\to\infty).
\]
If $f=0$, count only first hits. The same bound holds for hitting a fixed-width strip about a rational affine function, provided zero hits are counted only at the first occurrence. Indeed integer states in the strip fall on finitely many parallel rational lines.

The theorem gives necessary restrictions on candidate hit rows. It does not imply that any particular positive trajectory hits zero.

## 1. The support estimate

For $U=\sum_{i<t}u_i b^i$ put $W(U)=\sum_{i<t} i u_i b^i$. Leading zeros have no effect. Define
\[
R(h)=\sup_{S\in\mathbb Z} b^{-h}
\#\{S U-W(U)\bmod b^h:0\le U<b^h\}.
\]
We show $R(h)\ll_b(\log(2+h)/h)^\eta$ by adapting He's flatness and martingale argument.

Let $p^a\Vert b$. For any multiset $X$ of integers, consider the histogram modulo $b^k$ of $x+\sum_{i<k} w_i d_i$, with $x\in X$, all $b$ choices per digit and $w_i=b^i(S-i)$. Each nonzero weight covers levels $v_p(w_i)+1,\ldots,v_p(w_i)+a$. A zero weight covers none. Among $1,\ldots,ak$ let $D$ levels be uncovered. If the histogram is constant, $p^D$ divides $|X|$. Indeed at each uncovered level $s$ evaluate the generating polynomial at a primitive $p^s$-th root of unity. The uniform histogram vanishes, and no geometric digit factor vanishes. Therefore the multiset polynomial of $X$ (shift exponents to be nonnegative) is divisible by each of these distinct cyclotomic polynomials. Evaluate their product at one.

For each $i$ with $v_p(S-i)=1$, the last level of its interval is also the first level for $i+1$, or exceeds $ak$ at the boundary. These losses are distinct. Counting such $i$ by periods modulo $p^2$ gives $D\ge k(p-1)/p^2-1$.

Fix $S$. For a uniform random residue with successively revealed base-$b$ digits, let $M_j$ count length-$j$ words giving that residue modulo $b^j$. This is a nonnegative martingale of mean one with zero absorbing. At a node of multiplicity $m>0$, the histogram of descendant counts $k$ digits later is precisely the histogram above with $S$ replaced by $S-j$ and $X$ the multiset of carries from the $m$ prefixes. Choose
\[
k_m=\lceil p^2(v_p(m)+2)/(p-1)\rceil .
\]
Flatness is impossible, so at least one count is below $m$. By concavity, $\mathbb E\min(M_j,m)$ decreases by at least $b^{-k_m}\Pr(M_j=m)$ over the next $k_m$ steps. Summing over $0\le j<h$ telescopes to give $\sum_{j<h}\Pr(M_j=m)\le k_m b^{k_m}$. Hence for integers $B\ge2$,
\[
h\Pr(M_h>0)\le h/B+\sum_{1\le m<B}k_m b^{k_m}
\ll_b h/B+B^\gamma\log(2B),
\]
where the last inequality groups by $v_p(m)$ and uses $\gamma>1$. Optimizing $B$ proves the bound.

## 2. A uniform bound on common base powers

Ignore lines attaining values in $[0,M)$ at only finitely many positive rows. If integer values are possible, write $f(M)=(aM+c)/q$, with $0\le a\le q$, $\gcd(a,q)=1$, $q>0$ and $c$ an integer. On reversing the last $t$ quotient digits, starting with the most recent at position zero, one obtains
\[
b^t X_{M-t}=X_M+M U-W(U),\qquad
M V(U)\equiv Y(U)\pmod {b^t},
\quad V(U)=qU+a,\quad Y(U)=qW(U)-c.
\]
For the zero line, first hits force $b\nmid U$ since the last quotient is nonzero.

There is a fixed $J$ such that $b^J$ never divides both $V$ and $Y$ for the words under consideration. This is immediate for first zeros, for $\gcd(q,b)>1$, or for $a=0$ and $c\ne0$ (then $q=1$ and $b^J\mid U$ implies $b^J\mid W(U)$).

Otherwise $q$ is coprime to $b$ and $a>0$. Suppose arbitrarily large common powers exist. Let $\ell$ be the order of $b$ modulo $q$ if $q>1$, and $1$ if $q=1$. Put $D=b^\ell-1$ and $H=aD/q$. Modulo each $b^{k\ell}$, the unique solution of $qU+a=0$ is a string of $k$ copies of the $\ell$-digit block $H$. Thus modulo arbitrarily high powers of $b$,
\[
W(U)\equiv -W(H)/D+\ell H b^\ell/D^2
\]
by summing the geometric series and its weighted version (denominators are units). Clearing denominators, the integer $cD+qW(H)-a\ell b^\ell$ is divisible by arbitrarily high powers, hence zero. For $q>1$ this implies $q\mid\ell$, impossible since $\ell\le\varphi(q)<q$. For $q=1$ it gives $a=1$ and $c=b/(b-1)>0$, outside the state range.

## 3. Simultaneous divisibility in composite bases

For $g\mid b^t$ with $b^J\nmid g$, let $L$ be least with $g\mid b^L$. The number of words satisfying $g\mid V,Y$ is at most
\[
\frac{b^t}{g}(2/3)^{\max(0,L-J-2)}.
\]
If $g$ shares a factor with $q$, no word works. Otherwise, fixing the earlier low digits, the constraint on $V$ permits at most $b/d_i$ choices at digit $i$, where
\[
d_i=\gcd\!\left(b,g/\gcd(g,b^i)\right),\qquad \prod_{i<t}d_i=g.
\]
Indeed the digit lies in one residue class modulo $d_i$. For $i\ge J$ we have $d_i<b$.

When $L>J+2$, choose a prime $P$ attaining $L=\lceil v_P(g)/e\rceil$ with $P^e\Vert b$. For $J\le i\le L-3$, the constraint $Y-(i+1)V\equiv0\bmod P^{e(i+2)}$ eliminates higher digits, because the coefficient of digit $i+1$ vanishes. The coefficient of digit $i$ is $-qb^i$. Thus the digit must occupy one class modulo $P^{2e}$. Since $P^e\Vert d_i$, at most $\lceil(b/d_i)/P^e\rceil\le (2/3)b/d_i$ choices survive. Multiplication proves the estimate.

Consequently, with $g_U=\gcd(V(U),b^t)$,
\[
\sum_{U<b^t\,:\,g_U\mid Y(U),\ b^J\nmid g_U}g_U\ll_{b,J} b^t.
\]
The portion with $L>r$ is $O_{b,J}(b^t(5/6)^r)$, since the number of divisors of $b^L$ is polynomial in $L$.

## 4. Counting rows

Take $t=3r$ and $r\ge J$. Each word contributes at most $g_U$ rows modulo $b^{3r}$, so the tail $L>r$ is already negligible. Otherwise write $U=A+b^{2r}B$, $0\le A<b^{2r}$, $0\le B<b^r$. We have $g_U=\gcd(V(A),b^{2r})=g\mid b^r$. The congruence $MV(A)\equiv Y(A)\bmod b^{2r}$ fixes $M$ modulo $b^r$ if solvable. Now
\[
MV(A)\equiv Y(A)+q b^{2r}\big(W(B)+(2r-M)B\big)\pmod {b^{3r}}.
\]
The right side has at most $b^rR(r)$ values for fixed $A$. Each gives at most $g$ solutions for $M$, since $\gcd(V(A),b^{3r})=g$. Summing by Section 3 with length $2r$ proves that at most $O_{b,f}(b^{3r}(R(r)+(5/6)^r))$ classes occur. Choosing $r=\lfloor(\log_b N)/3\rfloor$ proves the theorem.

