# How close can a counterexample come to a cubic?

An interior pair consists of integers satisfying

$$
1<n<m<n^3,\qquad n^7+1\mid m^7+1.
$$

The following two results concern [OEIS A066023](https://oeis.org/A066023). Both leave the interior problem open.

## A bound verified in Lean

[CubeGap.lean](CubeGap.lean) proves that for every interior pair with $n\ge 10^{17}$,

$$
n^9 < 102000000000000000\,(n^3-m)^{11}. \tag{1}
$$

The theorem is `Geespe.A066023.candidate_gap`. Its hypotheses actually only require the lower bound on $n$, the upper bound on $m$ and divisibility. The file includes the relevant two sections of [LittleMimir's R5 proof](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a066023.R5.lean) and imports the upstream statement module. The final axiom check returned only propext, Classical.choice and Quot.sound with Lean 4.33.1.

Write $h=n^3-m$ and $N=n^7+1$. Take $G$ to be the remainder of $-((n^3-h)^7+1)$ modulo $N$ in the variable $n$. Search for a polynomial $A$ in the third power of $(N,G)$ with $5i+4j<105$ on each monomial $n^ih^j$. The 40-term polynomial in the file has an explicit identity

$$
 A=C_3G^3+C_2G^2N+C_1GN^2+C_0N^3.
$$

Thus $N^3$ divides $A$ on a candidate. In the only case of interest, $h^{11}\le n^9$, R5 gives $h^{10}>n^7$, so $h^3\ge50n^2$. Also $h^{13}\le n^{11}$ and $nh^2\ge10^{17}$. Each term other than the leading $101544619141929670\,n^{12}h^{11}$ can be compared with it by successive multiplications by $h^3/n^2$, $n^{11}/h^{13}$ or $nh^2$. The integer inequalities in the file prove

$$
0<A<102000000000000000\,n^{12}h^{11}.
$$

Inequality (1) follows from $n^{21}\le N^3\le A$. The [search script](find_gap.py) uses integer kernels and lattice reduction with python-flint 0.9.0. None of that search is trusted by the Lean proof.

## A uniform bound for moving cubic expressions

The rest of this note is a paper proof. It uses weighted polynomial interpolation and truncated Taylor expansions as in the earlier A066023 concentration argument. The two fiber sums below handle translations and the determinant estimates make the dependence on the translating polynomial explicit.

**Theorem.** Let $l\ge2$ be an integer. Put $\theta=1-1/l$. Let $q$ be a positive integer and let $P\in\mathbb Z[X]$ have degree at most three. Put $H=\max(q,\max_i|P_i|)$, where $P_i$ are its coefficients, and $B=100H$. Every interior pair satisfies

$$
 n>B^{10^{13}l^{10}}
 \quad\Longrightarrow\quad
 |qm-P(n)|> n^\theta. \tag{2}
$$

The coefficients and $q$ can vary with the input. In particular, for every fixed $\varepsilon>0$, one has $n^3-m>n^{1-\varepsilon}$ for all sufficiently large $n$, with a computable threshold. The threshold in (2) is far larger than the one in (1).

### Coordinates and Taylor data

Change signs to $x=-n$, $y=-m$ and replace $P(X)$ by $-P(-X)$ so that $z=qy-P(x)$ has the absolute value in (2). Thus $x^7-1\mid y^7-1$. Suppose $|z|\le n^\theta$ and $n>B^{10^{13}l^{10}}$. We can assume $P$ is nonconstant since otherwise $|z|\ge m-H>n^\theta$.

Give $X,Z$ weights $1,\theta$. Let $V_L$ denote the rational polynomials of weight at most $L$, and write $\|U\|_1$ for the sum of absolute coefficients of a polynomial. For integral $U\in V_L$,

$$
 |U(x,z)|\le \|U\|_1 n^L.
$$

Write $U^*(X,Y)=U(X,qY-P(X))$. For $s\ge1$ consider the image $J_s U$ of $U^*(X+u,Y+v)$ in the ring

$$
 \mathcal A_s=\mathbb Q[X,Y,u,v]/(X^7-1,Y^7-1,(u,v)^s).
$$

The usual monomials with $X,Y$ exponents below seven and total $u,v$ degree below $s$ give $49s(s+1)/2$ coordinates. Each coordinate of the image of $X^iZ^j$ is integral and bounded in absolute value by $B^{i+j}$. Indeed $\|X+u\|_1=2$ and $\|q(Y+v)-P(X+u)\|_1\le17H$. Reduction only combines or discards coefficients.

**Divisibility from Taylor data.** If $U,C$ are integral, $C(x,z)=0$, and $J_s U=(J_s C)D$ with $D$ integral in the indicated coordinates, then

$$
 (n^7+1)^s\mid 7^s s!\,U(x,z). \tag{3}
$$

The same holds for $J_s U=0$. To see this, work first over the rationals modulo $I^s$ with $I=(X^7-1,Y^7-1)$. Set

$$
 R=X\sum_{i=0}^{s-1}\binom{-1/7}{i}(X^7-1)^i,\qquad
 S=Y\sum_{i=0}^{s-1}\binom{-1/7}{i}(Y^7-1)^i.
$$

The formal binomial identity gives $R^7=S^7=1$ in this quotient. Substituting $(R,S,X-R,Y-S)$ for $(X,Y,u,v)$ gives $U^*=C^*D(R,S,X-R,Y-S)$ there. In expanding the last factor, discard all terms of total $I$-order at least $s$. Every remaining product of binomial coefficients has denominator dividing $7^s s!$ by the multinomial formula. Thus after multiplication by $7^s s!$ the assertion holds with an integral multiplier of $C^*$. Membership of the integral difference in $I^s$ over the rationals also holds integrally. Indeed $X^aY^b(X^7-1)^i(Y^7-1)^j$, with $0\le a,b<7$, form a triangular integral basis, and $I^s$ is spanned by the members with $i+j\ge s$. Evaluation proves (3).

### The first polynomial

Set $k=2l$, $L=7k-1$. Counting monomials by covering a triangle with unit squares gives

$$
 \dim V_L\ge L^2/(2\theta)>49k(k+1)/2.
$$

There is a nonzero integral $U\in V_L$ with $J_k U=0$ and $\|U\|_1\le B^{20000l^3}$. For the bound, choose an independent set of $r$ columns and express a further column by those columns using a nonzero $r$-row minor. Clearing denominators gives a relation of norm at most $(r+1)!\,M^r$ for entries bounded by $M$. Here $r\le400l^2$ and $M=B^{28l}$. By (3) and $7^k k!\,\|U\|_1<n$, we have $U(x,z)=0$.

Choose a primitive irreducible integral factor $C$ vanishing at $(x,z)$. Let $d=\deg_Z C$, $\delta$ its weight. We have $\delta\le L$ by additivity on products. Also

$$
 \|C\|_1\le B^{21000 l^3}.
$$

Indeed substitute $X=T,Z=T^{14l}$. Since the $X$-degree of $U$ and of each factor is below $14l$, the substitution preserves coefficient norms, and the resulting univariate degree is at most $400l^2$. The coefficient norm of a univariate integral factor of a nonzero integral polynomial $F$ is at most $2^{\deg F}\|F\|_1$. This follows by expanding the product of its linear factors and using multiplicativity of Mahler measure, the bound $M(F)\le\|F\|_1$ from Jensen's formula and $M\ge1$ for a nonzero integral polynomial. If $d=0$, the integer root bound gives $n\le\|C\|_1$, a contradiction.

### The only possible equality case

For each $\xi^7=\eta^7=1$ let $c_{\xi,\eta}$ be the total vanishing order of $C^*$ at $(\xi,\eta)$. Put $S_0=\sum c_{\xi,\eta}$. No fiber $C^*(\xi,Y)$ vanishes identically, as that would give a factor in $X$ over the rationals. Thus $S_0\le7d$. Also $\delta\ge\theta d$.

Suppose both equalities hold. Then $C$ can be scaled to be monic in $Z$. In each of the seven fibers every root of $C^*$ is a seventh root of unity, and its multiplicity in the fiber equals its total vanishing order. Let $T_j(X)$ be the sum of the $j$th powers of the $d$ roots in $Y$ counted with multiplicity. Write $R_0=P/q$ and $r=\deg P$. The first two elementary symmetric functions of the roots in $Z$ have degree at most $\lfloor\theta\rfloor=0$ and $\lfloor 2\theta\rfloor\le1$ respectively, with the second zero if $d=1$. Hence for a constant $b$ and a polynomial $E$ of degree at most one,

$$
 T_1=d R_0+b,\qquad T_2=d R_0^2+2bR_0+E.
$$

Fix a primitive seventh root $\zeta$. If $a_i$ is the multiplicity of $\zeta^i$ over $\zeta$, Galois conjugacy gives the same counts at the other primitive inputs with the corresponding labels. Over $1$ the six primitive outputs have a common multiplicity $t$. Consequently for $j=1,2$,

$$
 T_j(X)=\sum_{i=0}^6(a_i-t)X^{ji\bmod7}.
$$

Indeed the right side has the correct values at primitive inputs and at $1$ it is $d-7t$. Both sides have degree at most six. If $\alpha$ is the leading coefficient of $R_0$, comparing coefficients at degrees $r$ and $2r$ gives

$$
 d\alpha=a_r-t=d\alpha^2.
$$

Thus $\alpha=1$, $a_r=d$ and $t=0$. Every fiber is concentrated at $Y=X^r$ with total multiplicity $d$, and $R_0=X^r+\text{constant}$ by $T_1$. Therefore $C(X,-P(0))$ has at least seven zeros each of order at least $d$, yet degree at most $\theta d$. It vanishes identically, forcing $C$ to be a scalar multiple of $Z+P(0)$ by irreducibility. This would give $y=x^r$, impossible in the strict interval for each $r=1,2,3$.

### A second polynomial

We now have $7\delta/\theta-S_0\ge1/l$, since the weights have denominator $l$. Put $K=400l^3$, $W=7K-1$. Choose a monomial order refining weight and write $X^aZ^b$ for the leading monomial of $C$. Consider the span $V'$ of the monomials in $V_W$ that are not divisible by $X^aZ^b$. No nonzero member is divisible by $C$. Counting the bottom $b$ rows and the first $a$ columns above those rows gives

$$
 \dim V'\ \ge\ (b+a/\theta)(W-\delta)
   = (\delta/\theta)(W-\delta)>S_0K.
$$

The last inequality follows from $K/l=400l^2>392l^2\ge28l(1+\delta)$ and $\delta/\theta\le28l$.

Over the complex numbers $\mathcal A_K$ splits into the 49 truncated Taylor rings. At a point of order $c=c_{\xi,\eta}$, quotienting its ring by $J_K C$ leaves dimension

$$
 \binom{K+1}2-\binom{K-c+1}2\le cK.
$$

Indeed multiplication by its Taylor series has kernel exactly the terms of order at least $K-c$, by multiplication of the first nonzero homogeneous parts. Here $c\le d<K$. Dimensions of rational linear systems do not change on scalar extension. Thus some nonzero $Q\in V'$ satisfies $J_K Q=(J_K C)D$.

Use all the coefficients of $Q$ and of $D$ as unknowns in this last linear system. Clearing denominators by the minor construction above yields an integral solution with $Q\ne0$. In detail, the relations built from each nonpivot column span the kernel, so one has a nonzero $Q$ part. Rank is at most $49K^2$ and entries are bounded by

$$
 \max(B^{14K},\|C\|_1 B^{28l})\le B^{22000l^3}.
$$

Here $49K^2=7840000l^6$ and $\log_B(49K^2+1)\le 10l$ for $l\ge2$, using $l\le 2^l$. The minor bound therefore gives $\|Q\|_1\le B^{2\cdot 10^{11} l^9}$. Equation (3) and $7^K K!\,\|Q\|_1<n$ force $Q(x,z)=0$.

Finally the resultant in $Z$ of $C$ and $Q$ is a nonzero integral polynomial in $X$ by irreducibility and the choice of $V'$. It vanishes at $x$. Its coefficient norm is at most

$$
 (d+e)!\,\|C\|_1^e\|Q\|_1^d
 \le B^{7\cdot10^{12}l^{10}},\qquad e=\deg_Z Q\le14K,\quad d\le28l,
$$

by expanding the Sylvester determinant. More explicitly the base-$B$ logarithm is bounded by $5628l^3(10l)+5600l^3(21000l^3)+28l(2\cdot10^{11}l^9)$. This also covers $e=0$. A nonzero integer root of an integral polynomial is bounded in absolute value by its coefficient norm, a contradiction proving (2).

The argument does not force a candidate to be near one of the specified expressions. In particular it leaves open the existence of an interior pair far from all such cubics.

