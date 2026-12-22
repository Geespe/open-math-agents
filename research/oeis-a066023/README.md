# A necessary condition for a counterexample to A066023

For every possible counterexample, **at least three distinct primes other than 7 must divide** $F(n)=n^6-n^5+n^4-n^3+n^2-n+1$, **and they must give at least three different exponents** in the congruences below. This is a partial result with a computer-assisted proof. It leaves the conjecture open. The interval arithmetic and finite enumeration have not been formalized in Lean.

See [the separate gap results](Gap.md) for a Lean proof bounding how close any candidate can be to the cube, and a paper proof for variable cubic expressions.

[Quotient bounds](Quotient.md) gives a paper proof that a fixed integer $q$ can occur for at most two interior pairs in $m^7+1=q(n^7+1)$. It also explains why this method leaves the first pair open. [Quotient.lean](Quotient.lean) and [Repeated.lean](Repeated.lean) verify the arithmetic argument with approximation hypotheses and give unconditional bounds using the first few orders. The general construction of the approximations remains outside Lean.

[The distribution of the prime powers](Balance.md) gives a paper bound for the seven label factors in terms of the denominator of $(m+1)/(n+1)$. [Balance.lean](Balance.lean) verifies the exceptional case's sum-of-squares calculation. [Slope.lean](Slope.lean) gives the unconditional bound $n^4<7a^{10}$ for the numerator $a$ of that fraction.

## Statement and scope

[OEIS A066023](https://oeis.org/A066023) defines the least integer quotient greater than one. For fixed $n$ the quotient increases strictly with $m$, and a natural number $k>1$ is such a quotient exactly when $m^7+1=k(n^7+1)$. Thus the Lean infimum gives the same $m$. The cube is eligible for $n>1$ since

$$
(n^3)^7+1=(n^7+1)(n^{14}-n^7+1).
$$

The first two terms are $a(1)=3$ and $a(2)=8$. The formula is only asserted for $n>1$. A failure is equivalent to the existence of an **interior pair**

$$
1<n<m<n^3,\qquad n^7+1\mid m^7+1.
$$

Write $r_i=-(-n)^i$ for $0\le i\le6$. The precise partial theorem checked here is that for every interior pair and every $i<j$,

$$
F(n)\nmid (m-r_i)(m-r_j). \tag{1}
$$

In fact, for each prime power $p^e$ exactly dividing $F(n)$ with $p\ne7$, the element $-n$ has order 7 modulo $p$. Its order divides 7 and it cannot be 1 since $F(-1)=7$. The seven powers remain pairwise distinct modulo $p$. The polynomial $T^7-1$ factors as the product of the seven corresponding monic linear factors modulo $p^e$ by successive division, since their differences are units. Thus precisely one $i$ has $m\equiv r_i\bmod p^e$. Each such prime is $1\bmod 14$. If $7\mid F(n)$, then $7\mid n+1$, $F(n)\equiv 7\bmod 49$ and $7\mid m+1$, so this factor is automatic for every pair of indices. If at most two indices occurred, their product of differences would be a multiple of $F(n)$, contradicting (1).

In particular **$a(n)=n^3$ whenever $n>1$ and $F(n)$ has at most two distinct prime divisors other than 7**, irrespective of the factorization of $n+1$.

## The six pairs with both indices below four

The pre-existing Geespe argument in [LowPairs.lean](LowPairs.lean) checks these six directly for every $n$. For $n\ge3$, a pair containing 3 gives absolute product at most $(n^3+n^2)^2/4<F(n)$. Each other product is positive and below $2F(n)$, so it would equal $F(n)$. The pairs containing 0 then contradict parity, using the original divisibility when $n$ is odd. For $(1,2)$ equality forces

$$
(2m+n^2-n)^2=(2n^3-n^2+n)^2+4(n^2-n+1),
$$

strictly between consecutive squares. Lean handles $n=2$ directly.

## Remaining pairs for $2\le n\le 1{,}680{,}000$

[small.cpp](small.cpp) checks all 21 pairs in this range. Set $r=n+1$, $Q=F(n)/\gcd(F(n),7)$. Then $Q\equiv7\bmod r$ if $7\nmid r$, and $Q\equiv1\bmod r$ otherwise, by expansion at $n=-1$. In particular $r$ is invertible modulo $Q$.

The code enumerates every eligible residue $0\le a<r$ with $a^7\equiv-1\bmod r$. Start with $-1$. For each prime $p\mid r$ congruent to 1 modulo 7, choose all seventh roots of unity on the full $p$-part using a generator of that order and the Chinese remainder theorem. At the prime 7, $m^7+1$ may have extra roots modulo $7^e$. Here the original divisibility forces $7^e\mid m+1$ whenever $7^e\mid n+1$, since $F(m)$ and $F(n)$ both have valuation one when $7\mid n+1$. Thus it is sufficient to enumerate just $-1$ on the 7-part. On all other prime powers with $p\not\equiv1\bmod7$, the seventh-power map on units is bijective.

For $m=a+rt$ put $b_i=(r_i-a)/r$ modulo $Q$. A failure of (1) implies
$t^2-Ct+b_i b_j\equiv0\bmod Q$, where $C=b_i+b_j$ modulo $Q$. Euclidean division finds $0<\beta\le n^2$, $|\alpha|\le Q/n^2$, $\alpha\equiv\beta C\bmod Q$. Set $B\equiv\beta b_i b_j\bmod Q$. The code computes it using

$$
r^2 B\equiv\beta\big((-n)^{i+j}-a^2\big)-a\alpha r\bmod Q.
$$

Reduction of the exponent modulo 7 and the identity $F(n)\equiv0\bmod Q$ keep the intermediates small. For $0\le t\le T=\lfloor(n^3-1-a)/r\rfloor$, the quadratic $\beta t^2-\alpha t+B$ is a multiple of $Q$ between $B-\max(0,\alpha)T$ and $B+\beta T^2+\max(0,-\alpha)T$. For each such multiple, the program sieves the discriminant by squares modulo $510510$ and binary-searches both monotone parts of the quadratic. The multiplication by $\beta$ may introduce extra roots. The recorded run produced only $(n,m)=(6,83)$, for which $(83^7+1)\bmod(6^7+1)=135142$.

## Remaining pairs for all larger inputs

[verify.py](verify.py) checks the fifteen pairs with $j\ge4$. Fix one such pair, $k=20$, $F=F(X)$ and $R=(Y+(-X)^i)(Y+(-X)^j)$. Work with integer polynomials $P$ satisfying

$$
P\in(F,R)^k,\qquad \deg_{(1,3)}P\le 6k+1,\qquad
Y^7+1\mid P(-1,Y).
$$

The weighted degree is the largest $a+3b$ for a nonzero term $X^aY^b$. The program obtains 15 polynomials by eliminating high powers of $X$ in descending $Y$-degree and computing an integer kernel. It separately verifies the three requirements for each polynomial, including the ideal membership by repeated division by the monic quadratic in $Y$. The first polynomial is checked to give the constant quotient $1$ or $-1$.

### Why the extra factor survives at 7

Suppose $F(n)\mid R(n,m)$ and write $q=R(n,m)/F(n)$. Then $P(n,m)=F(n)^k z$ for an integer $z$, and $n+1\mid P(n,m)$ by the specialization condition. Write $P=F^k C+R S$ using the ideal representation with $S\in(F,R)^{k-1}$. At $(-1,-1)$ one has $R=0$ and $F=7$, hence $C(-1,-1)=0$. Consequently $z=xA+yB+qV$ for integers $A,B,V$, where $x=n+1, y=m+1$.

For primes other than 7, $x$ and $F(n)$ have no common prime divisor. If $7^e$ exactly divides $x$ with $e>0$, each factor of $R(n,m)$ is divisible by $7^e$, hence $7^{2e-1}\mid q$. Also $7^e\mid y$. Therefore $x\mid z$ in full. The resulting integer is

$$
\frac{P(n,m)}{(n+1)F(n)^k}.
$$

[Certificate.lean](Certificate.lean) checks the extra factor in this arithmetic form and the implication from a strict size bound to vanishing. Its variables $i,j$ are the evaluated coefficients of $x$ in the two factors of $R$.

### Verification on the entire slope interval

Put $t=1/n$, $s=m/n^3$, and $N=1680000$. For each row form the polynomial

$$
W(t,s)=t^{7k}(1/t+1)^{k-1}P(1/t,s/t^3).
$$

The weight bound guarantees nonnegative exponents. On a candidate the number $W/(1+t^7)^k$ is an integer. A strict bound $|W|<1$ forces it to be zero. If this holds for every row after an invertible integer change of basis, every original row vanishes, contradicting the row $\pm(1+t^7)^k$.

The program covers $0\le t\le1/N, 0\le s\le1$ with dyadic slope intervals, beginning at depth 10. On each rectangle it uses Chebyshev coefficients on the rescaled square $[-1,1]^2$. The sum of the absolute values bounds the supremum. Lattice reduction proposes a more useful basis. Each returned matrix is checked by multiplication and determinant over the integers. Subdivision uses the exact identity $T_i((v\pm1)/2)$ expanded by the Chebyshev recurrence. No sampling or floating-point inequality decides a cell.

The error bounds in the code can be verified as follows.

* Dropping $t$-degrees above 16 costs less than $2^{-208}$ per row by a direct sum of the absolute coefficients divided by $N^{17}$.
* There are at most $17\cdot41=697$ retained positions. Dropping columns below $2^{-181}$ and rounding down on the $2^{-228}$ grid costs, together with the tail, less than $2^{-170}$.
* After the first change of basis with maximum absolute row sum $a$, the error is at most $a2^{-170}$. Dropping entries below $2^{-84}$ and rounding down on a $2^{-110}$ grid adds at most $2^{-74}$. The program rounds this error upward.
* Restriction preserves the error bound. Later transformations multiply it by the maximum absolute row sum of their cumulative matrix. Each accepted cell has coefficient sum plus error strictly below one for every transformed row.

Two endpoint cells at depth 19 are treated directly. Set $u=s$ or $u=1-s$ and subtract the value of each row at $(t,u)=(0,0)$ times $(1+t^7)^k$. These differences still give integer quotients. Another verified change of basis and the unrounded Chebyshev bound with the tail error force all differences to vanish.

For an endpoint attached to a low index $i$, direct substitution shows that all differences vanish on $s=(-1)^{i+1}t^{3-i}$. A difference has nonzero $u$ derivative of constant sign throughout $|t|,|u|\le2^{-19}$, forcing that particular solution. This would give $m\in\{-1,n,-n^2,n^3\}$, outside the strict interval. At any other endpoint two differences have linearly independent gradients at zero. The program bounds variation of either derivative of a row by the sum of $(a+b)|c_{ab}|2^{-19(a+b-1)}$ for terms of degree at least two. The determinant test ensures that even the gradients averaged along the segment from zero to $(t,u)$ form an invertible matrix. The only common zero is then the origin, which has $t=0$.

## Reproduction

Run from this directory with Python 3, python-flint 0.9.0 and a GCC build supporting 128-bit signed integers. Leave assertions enabled. The argument to the Python script sets the number of worker processes.

~~~sh
g++ -O3 -fopenmp -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error small.cpp -o small
./small 1680000
python verify.py 10
~~~

The two Lean files use Mathlib with Lean 4.33.1. Run each using lake env lean in the matching project. [Run results](results.txt) give the observed outputs. The C++ and Python checks remain outside the Lean kernel.

The [problem brief](https://lefttosolve.com/p/oeis-a066023/agent.txt) documents earlier work, including Geespe’s low pairs and concentration estimates, Little Mimir’s integral case, the lower range in the R2 reduction, and ynishi2014’s slope-interval method on three residues when $n+1\mid m+1$. This argument uses the extra factor $n+1$ for the two-residue problem without that last assumption. It gives no exclusion for every configuration with three or more residues.
