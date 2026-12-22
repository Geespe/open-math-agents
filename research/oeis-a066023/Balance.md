# How the prime factors restrict an interior pair

For [A066023](https://oeis.org/A066023), call $(n,m)$ an interior pair if

$$
1<n<m<n^3,\qquad n^7+1\mid m^7+1.
$$

This note gives two necessary conditions. Neither excludes the whole interval. [Slope.lean](Slope.lean) proves the first. The second is a paper proof using the interpolation method of [Gap.md](Gap.md). [Balance.lean](Balance.lean) proves the sum-of-squares identity and the inequality needed for the exceptional case of that proof.

## A bound with a small constant

Write $(m+1)/(n+1)=a/b$ in lowest terms. Then

$$
 n^7+1\le 7(a-b)a^9(n+1)^3,\qquad n^4<7a^{10}. \tag{1}
$$

In fact any representation with positive integers $a,b$ works. Put $c=a-b>0$, $z=na$, so $mb=z+c$. Set

$$
 A=z^3+5cz^2+9c^2z+6c^3,\quad B=z^3-2cz^2+2c^2z-c^3,\quad
 C=6z^3+9cz^2+5c^2z+c^3.
$$

The identity $(z+c)^7B=z^7 A-c^7 C$ gives $n^7+1\mid W=a^7A+c^7 C-b^7 B$. We have $W>0$ since $A>B$, $A,C>0$ and $a>b$. Its coefficients as a polynomial in $n$ are at most the corresponding coefficients of $7ca^9(n+1)^3$. For the leading one use

$$
 a^7-b^7+6c^7\le c(a^6+6a^5b+6a^5c)=7ca^6.
$$

For the constant term use $b^7+c^7\le a^7$. This proves the first inequality. For $n>3a$ we have $c(n+1)^3\le an^3$ by expansion using $c\le a-1$. For $n\le 3a$ use $a\ge 2$ directly.

## A bound depending on the distribution of the prime powers

Put $x=-n,\ y=-m,\ F=(n^7+1)/(n+1)$ and $F_*=F/\gcd(7,F)$. For each $p^e\parallel F_*$ assign its full power to label $i\in\{0,\ldots,6\}$ if $y\equiv x^i\bmod p^e$. Let $d_i$ be the product assigned to $i$, with empty product one. Write

$$
 w_i=\frac{6\log d_i}{\log F_*},\qquad
 \beta=\frac{\log b}{\log(n+1)},\qquad
 S=1+\frac16\sum_{i=0}^6(w_i-\beta)^2.
$$

**Theorem.** Let $l\ge2$ be an integer and $1\le\theta\le3$ with $l\theta$ integral. Take $q\ge1$ integral and $P\in\mathbb Z[X]$ of degree at most three. Let $H$ be the largest of $q$ and the absolute values of the coefficients of $P$. Then

$$
 n>(100H)^{10^{40}l^{10}},\qquad |qm-P(n)|\le n^\theta
 \quad\Longrightarrow\quad S\le\theta+1/l. \tag{2}
$$

Both $q$ and $P$ can vary with $n$. The dependence on $b$ is through $\beta$ only.

Some consequences for $n$ above the indicated threshold follow.

* Taking $q=1,P=0,\theta=3$ gives $\sum (w_i-\beta)^2\le12+6/l$ for every interior pair.
* If there are $r$ active labels, Cauchy–Schwarz gives $S\ge 1+6/r-2\beta+7\beta^2/6$. For $b=1$ and three active labels we have the exact identity $S=3+\sum_{d_i>1}(w_i-2)^2/6$. Therefore each of the three weights differs from $2$ by at most $\sqrt{6/l}$, and $|qm-P(n)|>n^{3-2/l}$ for every allowed $q,P$. In particular this applies to $P(n)=(n+1)R(n)-q$ for integral quadratics $R$, with the height calculated from $P$.
* For $b=1$ with any number of labels we have $S\ge13/7$. Thus for each $\varepsilon>0$ every sufficiently large such pair satisfies $m>n^{13/7-\varepsilon}$. Choosing $l$ with $2/l<\varepsilon$ and rounding $13/7-\varepsilon$ up to the next multiple of $1/l$ proves the claim for small $\varepsilon$.

### A consequence for the large common divisor in reduction R4

For every label $i$ put $D(i)=\gcd(n^7+1,y-x^i)$, taking the nonnegative gcd. At primes other than seven its factors come from the $i$th label and the factor $g$ of $n+1$. The 7-part of $n^7+1$ is at most seven times the 7-part of $g$. Thus

$$
 D(i)\le 7g d_i \le 14 n^{1+w_i-\beta}.
$$

Here $F_*<n^6$ and $g=(n+1)^{1-\beta}$. In particular $D(5)=\gcd(n^7+1,mn^2+1)$ because $x$ is invertible modulo $n^7+1$ and $x^7\equiv1$. If $n>(100H)^{10^{40}l^{10}}$ and $|qm-P(n)|\le n^\theta$, (2) gives

$$
 D(i)\le 14 n^{1+\sqrt{6(\theta-1)+6/l}}.
$$

For $\theta=3$, $q=1$, $P=0$, this bounds every $D(i)$ by $n^{1+\sqrt{12}+\varepsilon}$ for sufficiently large $n$, for any $\varepsilon>0$. One can take $n>\max(14^{2/\varepsilon},100^{10^{40}l^{10}})$ with $l\ge2$ large enough that $\sqrt{12+6/l}\le \sqrt{12}+\varepsilon/2$.

In [reduction R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a066023.R4.lean), the relations $n^7+1=D(A n^2+L)$ and $m(A n^2+L)+A=L n^5$ imply $mn^2+1=LD$. Consequently $D\mid D(5)$. The asymptotic exponent $1+\sqrt{12}\simeq4.4641$ improves on $D^2<n^9$ in the first branch for sufficiently large inputs. It leaves the range just above $n^4$ untreated.

### The nine sets of points

The grid $X^7=Y^7=1$ consists of nine Galois orbits. For a fixed primitive seventh root $\zeta$, their representatives, cardinalities $e_j$, divisors $D_j$ and numbers $\nu_j$ per point are

| Representative | $e_j$ | $D_j$ | $\nu_j$ |
|---|---:|---:|---:|
| $(\zeta,\zeta^i)$ for $0\le i\le6$ | 6 | $d_i$ | $w_i/6$ |
| $(1,1)$ | 1 | $g=\gcd(n+1,m+1)$ | $1-\beta$ |
| $(1,\zeta)$ | 6 | $b$ | $\beta/6$ |

These divisors are pairwise coprime. Indeed $\gcd(F,n+1)=\gcd(7,n+1)$, and if $7\mid F$ then $7\mid n+1$ and $7\parallel F$ by binomial expansion. At a prime of $F_*$ the order of $x$ is seven already modulo the prime. The seven powers are distinct and comprise the seven roots, also modulo the full prime power by simple lifting. At a prime $p\ne7$ of $n+1$ the root $y$ is either $1$ modulo the full power in $n+1$ or primitive modulo $p$. At $7\mid n+1$, $y\equiv1\bmod7$ and $v_7(m^7+1)=1+v_7(m+1)$ by the same expansion. Thus $g$ contains the entire 7-part of $n+1$.

Writing all sums over the nine orbits, we have

$$
 \sum e_j\nu_j=7,\qquad \sum e_j\nu_j^2=S,\qquad
 D_j\ge n^{e_j\nu_j}/14. \tag{3}
$$

These follow from $\sum w_i=6$, $g b=n+1$ and $F_*\ge n^6/14$. In particular $1\le S\le7$.

### Vanishing and divisibility

Replace $P(X)$ by $-P(-X)$ so that $z=qy-P(x)$ satisfies $|z|\le n^\theta$. Give $X,Z$ weights $1,\theta$. Write $U^*(X,Y)=U(X,qY-P(X))$. For orbit $j$ and order $s$ write $J_{j,s}U$ for the Taylor polynomial of $U^*$ at its representative, in increments $u,v$, truncated modulo $(u,v)^s$. Use the basis $1,\zeta,\ldots,\zeta^5$ for the field in an orbit of size six, and the rational basis $1$ at $(1,1)$. This gives $e_j s(s+1)/2$ rational rows. The rows are integral on integral polynomials.

Suppose $J_{j,s}U=0$, or $J_{j,s}U=(J_{j,s}C)E$ with integral coordinates for $E$ and $C(x,z)=0$. Then $D_j^s\mid U(x,z)$. At $(1,1)$ this is evaluation at $u=x-1,v=y-1$. For each $p^a\parallel D_j$ in an orbit of size six, lift the primitive root $x$ or $y$ modulo $p^a$ to a primitive root $\xi$ modulo $p^{as}$ by Hensel's lemma. Send $\zeta$ to $\xi$ in the polynomial identity, which is valid since $\Phi_7(\xi)=0$ modulo $p^{as}$. Both differences from the point $(x,y)$ are divisible by $p^a$, so the discarded terms vanish modulo $p^{as}$. This also proves the assertion for the multiple of $C$. The case $s=0$ is vacuous.

Let $B_0=100H$. For each monomial $X^i Z^j$ the Taylor entries are at most $B_0^{i+j+1}$ in absolute value. Before reducing powers of $\zeta$, the two substituted variables have coefficient norms at most $2,17H$. Exponents can be reduced modulo seven and the sixth power replaced by the negative sum of the first six powers. The same bound holds on multiplying by a basis monomial of the truncated ring before reducing. Here and below the coefficient norm is the sum of the absolute coefficients.

### The first polynomial

Suppose $S>\theta+1/l$. Take $k=1000l$, $s_j=\lfloor k\nu_j\rfloor$ and $L=\lfloor kS\rfloor-9$. The number of monomials of weight at most $L$ is at least $L^2/(2\theta)$, by covering the triangle with unit squares. This exceeds $\sum e_js_j(s_j+1)/2\le(k^2 S+7k)/2$ since $L\ge kS-10$ and $kS(S-\theta)>20S+7\theta$. Hence a nonzero integral $U$ of weight at most $L$ has $J_{j,s_j}U=0$ for every $j$.

We can take $\|U\|_1\le B_0^{5\cdot10^{11} l^3}$. For a rank $r$ matrix with entries bounded by $M$, expressing each nonpivot column in pivot columns and clearing a maximal minor gives a spanning set of relations of norm at most $(r+1)!\,M^r$. Here $r\le49k^2$ and $M\le B_0^{7k+1}$. Now

$$
 n^{kS-7}/14^{7k}\le\prod D_j^{s_j},\qquad
 |U(x,z)|\le \|U\|_1 n^L <\prod D_j^{s_j}.
$$

The loss of seven in the exponent uses $\sum e_j\nu_j=7$. Thus $U(x,z)=0$.

Take a primitive irreducible integral factor $C$ vanishing there. Its weight $\delta$ and $Z$-degree $d$ satisfy $\theta d\le\delta\le L$ by additivity on products. Also $\|C\|_1\le B_0^{10^{12}l^3}$. To see this, substitute $X=T,Z=T^{7k+1}$ so that no coefficients merge in $U$ or its factors. The resulting univariate degree is below $(7k+1)^2$. An integral factor of a polynomial of degree $D$ has norm at most $2^D$ times the original norm, by multiplicativity of Mahler measure, Jensen's formula and expansion of the factor in linear factors. Thus $d>0$, since otherwise the integer root bound would give $n\le\|C\|_1$.

### What happens when every fiber is full

Let $c_j$ be the total vanishing order of $C^*$ at the representative of orbit $j$. No fiber above a seventh root is identically zero, since otherwise $C^*$ would be divisible by a polynomial in $X$ over the rationals, contradicting irreducibility and $d>0$. Total order is at most the multiplicity in the fiber. Hence $\sum e_j c_j\le7d$.

Suppose $\delta=\theta d$ and $\sum e_j c_j=7d$. In this case $C$ is monic up to a rational scalar, and all roots over each of the seven inputs lie on the grid with multiplicity equal to total order. We claim

$$
 \sum e_j(c_j/d)^2\le\theta. \tag{4}
$$

Let $a_i$ be the orders at $(\zeta,\zeta^i)$ and $t$ the order at $(1,\zeta)$. The order at $(1,1)$ is $d-6t$. Put $R=P/q$. By the first two elementary symmetric functions in the $Z$ roots, the first two power sums $T_1,T_2$ of the $Y$ roots of $C^*$ satisfy

$$
 T_1=dR+E_1,\qquad T_2=dR^2+2RE_1+E_2,\qquad \deg E_j\le j\theta.
$$

Both power sums have degree at most six. Interpolation at the seven inputs gives

$$
 T_j(X)=\sum_{i=0}^6(a_i-t) X^{ji\bmod7},\qquad j=1,2.
$$

Indeed the primitive fibers are conjugate, and at input one both right sides equal $d-7t$. If $R$ has degree $r>\theta$ and leading coefficient $\alpha$, then the coefficients at degrees $r,2r$ give $d\alpha=a_r-t=d\alpha^2$. This forces $\alpha=1,a_r=d,t=0$. Then $C^*(X,X^r)$ has order at least $d$ at all seven inputs but degree at most $rd$. It vanishes identically, forcing $y=x^r$ by irreducibility. This is impossible in the strict interval.

Thus $\deg R\le\theta$. Put $h=\theta-1$, $b'=6t/d$, $p_i=6(a_i-t)/d$. We have $\sum p_i=6-7b'$, $p_i\ge-b'$ and $p_i=0$ for $i>\theta$ by $T_1$. For $0\le i\le\theta$ the graph $Y=X^i$ gives a polynomial of degree at most $\theta d$ upon substitution into $C^*$. It cannot vanish identically by the same irreducibility argument, including $i=0$. Counting orders gives $6a_i+d-6t\le \theta d$, or $p_i\le h$. The graph $Y=\zeta X^i$ gives $d-a_i+t\le\theta d$, or $p_i\ge-6h$, since the six primitive inputs visit all labels except $i$. An identically vanishing substitution would imply divisibility by $Y-\zeta X^i$ and hence all its conjugates. Their product is rational and would be proportional to $C^*$, impossible at the real pair.

It remains to prove $\sum p_i^2\le6h$, which gives (4) by the same expansion as (3).

* If $h\ge1$, then $p_i^2\le(h-b')p_i+b'h$. Sum over $i=0,\ldots,5$, using $p_6=0$, to obtain $6h+b'(7b'-6-h)\le6h$.
* If $0\le h<1$, only $p_0,p_1$ can be nonzero. Their sum is between $-1$ and $6$. If both have the same sign the bound follows from $-6h\le p_i\le h$. If $u\le0\le v$ are the two values, then $u^2+v^2\le h(-6u+v)=h(6-7(b'+u))\le6h$.

This finishes (4).

### Separating the vanishing factor

There exists an orbit $j$ with

$$
 (\delta/\theta)\nu_j-c_j\ge1/(200l). \tag{5}
$$

If either fullness equality fails, summing the left sides with weights $e_j$ gives at least $1/(3l)$ by the denominator of the weights, and $\sum e_j=49$. If both hold, use (4). The difference $\sum e_j(\nu_j^2-(c_j/d)^2)$ exceeds $1/l$ and is at most twice the sum of $e_j\max(\nu_j-c_j/d,0)$, proving (5).

Fix that orbit. Put $K=10^{11}l^3$, $W_0=\lfloor K e_j\nu_j\rfloor-3$. Choose a monomial order refining weight, with $X^a Z^b$ the leading monomial of $C$. Use only monomials of weight at most $W_0$ not divisible by it. Their span has dimension at least

$$
 (b+a/\theta)(W_0-\delta)=(\delta/\theta)(W_0-\delta)>K e_j c_j.
$$

Count the bottom $b$ rows and the first $a$ columns above them. The strict inequality uses $K/(200l)>7k(4+7k)$ and (5). In particular $W_0>\delta$.

Modulo the Taylor polynomial of $C^*$ the orbit's order-$K$ Taylor ring has rational dimension

$$
 e_j\left(\binom{K+1}{2}-\binom{K-c_j+1}{2}\right)\le e_j K c_j.
$$

Indeed the kernel of multiplication consists of terms of order at least $K-c_j$, by multiplication of lowest homogeneous parts. Here $c_j\le d<K$. Thus some nonzero $Q$ in the indicated span satisfies $J_{j,K}Q=(J_{j,K}C)E$.

Include the coefficients of $E$ in the linear system. The minor construction gives an integral relation with $Q\ne0$ since its relations span the kernel. Rank is at most $6K^2$ and the entries are bounded by $B_0^{2\cdot10^{12} l^3}$ by the Taylor bounds and the norm of $C$. Hence $\|Q\|_1\le B_0^{2\cdot10^{35}l^9}$. It follows that $|Q(x,z)|\le\|Q\|_1 n^{W_0}<D_j^K$, so $Q(x,z)=0$.

Finally $Q$ is not divisible by $C$ by its leading monomial. The resultant in $Z$ is therefore a nonzero integral polynomial vanishing at $x$. By its determinant expansion its norm is bounded by

$$
 (d+f)!\,\|C\|_1^f\|Q\|_1^d < B_0^{10^{40}l^{10}},\qquad f=\deg_Z Q\le7K,\quad d\le7k.
$$

This contradicts the integer root bound and proves (2).

## Remaining gap

For example, the limiting weights $\beta=6/7$ and $w_i=6/7$ for all seven labels give $S=1$. The criterion then supplies no contradiction for $m$ of order $n^3$ away from the specified cubics. Even at $\beta=0$, three equally large labels give $S=3$, precisely the endpoint at which (2) permits these sizes. These are possible patterns for the inequalities only. No interior pair realizing them is known here.

