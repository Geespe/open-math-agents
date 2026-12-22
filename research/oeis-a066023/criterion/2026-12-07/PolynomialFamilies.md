# Polynomial families for OEIS A066023

Suppose $N,M\in\mathbb Z[t]$, $N$ is monic of degree $d>0$, and $N(t)^7+1\mid M(t)^7+1$ for infinitely many positive integers $t$ satisfying $N(t)<M(t)<N(t)^3$. We show that such a pair of polynomials cannot exist. The argument concerns a fixed polynomial parametrization. It gives no bound for individual integer pairs. The integer conjecture is recorded in [OEIS A066023](https://oeis.org/A066023).

Write $X=-N$, $Y=-M$, and $e=\deg M$. Polynomial division by the monic polynomial $N^7+1$ gives an integral remainder of smaller degree. At each sufficiently large specialization in the hypothesis, the remainder is a multiple of $N(t)^7+1$ of smaller absolute value. It therefore vanishes at infinitely many integers and is identically zero. Thus $X^7-1\mid Y^7-1$ in $\mathbb Q[t]$, and the growth condition gives $e\le 3d$.

## The fiber at 1

In fact, let $X,Y\in\mathbb Z_{(7)}[t]$, where $\mathbb Z_{(7)}$ consists of rationals with denominator prime to 7. Assume that the leading coefficient of $X$ is a unit in this ring and $X^7-1\mid Y^7-1$ in $\mathbb Q[t]$. Division by a polynomial with unit leading coefficient gives a quotient in $\mathbb Z_{(7)}[t]$. Reducing modulo 7 gives

$$
(\overline X-1)^7\mid(\overline Y-1)^7.
$$

Unique factorization in $\mathbb F_7[t]$ gives $\overline X-1\mid\overline Y-1$. Lifting the quotient yields $Y-1=(X-1)V+7W$ for some $V,W\in\mathbb Z_{(7)}[t]$. Every root $\alpha$ of $X-1$ is integral over $\mathbb Z_{(7)}$. Consequently $Y(\alpha)-1=7W(\alpha)$ has 7-adic valuation at least 1 in any extension of the valuation normalized by $v(7)=1$. At the same time $Y(\alpha)^7=1$. Every primitive seventh root $\zeta$ has $v(1-\zeta)=1/6$. Indeed, its reduction in residue characteristic 7 is 1, each $1+\zeta+\cdots+\zeta^{j-1}$ for $1\le j\le6$ reduces to the unit $j$, and $\prod_{j=1}^6(1-\zeta^j)=7$. Hence $Y(\alpha)=1$.

If $X-1$ vanishes to order $h$ at $\alpha$, so does $X^7-1$. Since seventh roots of unity are simple in characteristic zero, $Y-1$ vanishes there to order at least $h$. This proves $X-1\mid Y-1$ with all multiplicities.

## The trace on the seven fibers

Let $X,Y\in\mathbb Q[t]$ satisfy $X^7-1\mid Y^7-1$. Fix a primitive seventh root $\zeta$. Let $c_i$ count the roots of $X(t)=\zeta$ with $Y(t)=\zeta^i$, counting multiplicity in $X(t)-\zeta$, for $0\le i\le6$. Then $\sum_i c_i=d$. Galois conjugation gives the same counts on $X(t)=\zeta^a$ with labels $Y(t)=(\zeta^a)^i$, for $1\le a\le6$.

The fiber trace $T(s)=\sum_{X(t)=s}Y(t)$, with roots repeated by multiplicity, belongs to $\mathbb Q[s]$ by the symmetric polynomial theorem applied to the roots of $(X(t)-s)/\operatorname{lc}(X)$. These roots have size $O(|s|^{1/d})$ as $|s|\to\infty$, so $\deg T\le\lfloor e/d\rfloor$. In particular, if $e\le3d$, then

$$
T(s)=\sum_{i=0}^5(c_i-c_6)s^i.
$$

Both sides have degree at most 5 and give $\sum c_i\zeta^i$ at $s=\zeta$. Their equality follows from the degree-six minimal polynomial $1+s+\cdots+s^6$.

If $e<3d$ and $X-1\mid Y-1$, then $T(1)=d$. The displayed identity gives $T(1)=d-7c_6$, hence $c_6=0$. Since $\deg T\le2$, we also have $c_3=c_4=c_5=0$. For $i=0,1,2$, $Y-X^i$ vanishes on the fiber at 1 to total order at least $d$. On the six primitive fibers its zeros with label $i$ contribute at least another $6c_i$. Indeed, at a root of $X-z$ of order $h$ with $Y=z^i$, both $Y-z^i$ and $X^i-z^i$ vanish to order at least $h$, using $X^7-1\mid Y^7-1$ for the first. If none of the three differences vanishes identically, then

$$
d+6c_i\le\deg(Y-X^i)\le\max(e,2d)<3d
$$

for each $i$. This would give $c_0+c_1+c_2<d$. Therefore $Y\in\{1,X,X^2\}$, giving $M\in\{-1,N,-N^2\}$. Each identity excludes $N<M<N^3$ for large positive $t$.

The same conclusion for $e<3d$ applies to rational-coefficient $X,Y$ whenever $d\le5$. Every root of $X-1$ then has degree at most five over $\mathbb Q$. Its field cannot contain a primitive seventh root, whose degree is six. Thus $Y=1$ on that fiber, and the multiplicity argument gives $X-1\mid Y-1$.

## The case of cubic growth

Suppose $e=3d$, now allowing arbitrary rational coefficients and arbitrary behavior over 7. On the fiber $X=1$, each nontrivial seventh root occurs as a value of $Y$ with the same multiplicity $u$ by Galois symmetry. For $j=1,2$ write $T_j(s)$ for the fiber trace of $Y^j$. For $0\le k\le6$ let $[jk]_7$ be the least nonnegative residue of $jk$ modulo 7. At all seven seventh roots of unity, and hence identically by the degree bound $\deg T_j\le3j\le6$, we have

$$
T_j(s)=\sum_{k=0}^6 c_k s^{[jk]_7}-u(1+s+\cdots+s^6).
$$

Indeed at a primitive root this is the label identity. At 1 both sides are $d-7u$. Put $\lambda=\operatorname{lc}(Y)/\operatorname{lc}(X)^3$. Since $Y(t)/X(t)^3\to\lambda$ on every branch above infinity, the coefficient of $s^{3j}$ in $T_j$ is $d\lambda^j$. In the displayed formula that coefficient is $c_3-u$ for both $j=1$ and $j=2$. Consequently $d\lambda=d\lambda^2$. Cubic growth implies $\lambda\ne0$, so $\lambda=1$ and $c_3=d+u$. Since $c_3\le d$, all $d$ labels are 3. The polynomial $Y-X^3$ thus vanishes with the required multiplicities on all six primitive fibers. Its degree is at most $3d$, so it vanishes identically.

Together these arguments rule out a fixed polynomial family of interior integer solutions whenever the base has degree at most five, whenever the candidate has degree three times the base degree, or whenever both polynomials are 7-integral and the leading coefficient of the base is a 7-adic unit. For rational coefficients, the passage from infinitely many integral specializations to polynomial divisibility uses ordinary division over $\mathbb Q$ followed by clearing one fixed common denominator in the quotient and remainder.
