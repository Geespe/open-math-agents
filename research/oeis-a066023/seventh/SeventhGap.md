# OEIS A066023 · Two results for integer pairs

**Status.** The conjecture remains open in this work. The two Lean proofs below compile with Lean 4.33.1 and the project imports. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite search for gaps up to 40 is a separate Python computation.

## What remains to prove

[OEIS A066023](https://oeis.org/A066023) asks for the least integer quotient greater than one of the form $(m^7+1)/(n^7+1)$. The [Lean definition](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a066023.lean) minimizes the natural number $m$. These choices give the same answer for $m$ because the quotient strictly increases with $m$. For $n>1$ the cube works since
\[
(n^3)^7+1=(n^7+1)(n^{14}-n^7+1).
\]
The claim is therefore equivalent to the absence of a pair
\[
1<n<m<n^3,\qquad n^7+1\mid m^7+1.
\]
For example, $a(2)=8$, and the excluded input has $a(1)=3$.

In [reduction R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a066023.R4.lean), put
\[
D=\gcd(n^5-m,n^2m+1),\quad a=(n^5-m)/D,\quad b=(n^2m+1)/D.
\]
Here $a,b$ are the variables $A,L$ in the project, and $a$ alone denotes a coordinate. Then $\gcd(a,b)=1$, $S=an^2+b$, $DS=n^7+1$ and $mS=bn^5-a$. The results below concern the branch $a<n$, where R4 and its first child give $0<b<a<n<a^2$ and $na<b^3$. The branch $a\ge n$ and large gaps in the first branch remain unresolved.

## A height bound independent of the shifted ratio

[SeventhGap.lean](SeventhGap.lean) proves the following statement over the integers. Suppose
\[
0<b<a<n<a^2,\quad (a,b)=1,\quad na<b^3,\quad an^2+b\mid n^7+1.
\]
Then for $d=a-b$,
\[
\boxed{n<1024d^8.}
\]
In particular, fixing $d$ gives a finite problem even if $(m+1)/(n+1)$ is fractional. The theorem does not require an output $m$.

To prove it, reduce $n^7+1$ modulo $S$ after multiplying by $a^3$. This gives the integer $c=(nb^3-a^3)/S$. The hypotheses give $0<c<a$. Reducing $cS=nb^3-a^3$ modulo $a$ and cancelling $b$ shows that $j=(nd^2-c)/a$ is integral. Substituting $b=a-d$ and $c=nd^2-aj$ gives
\[
P(n)=(n-1)a^2+((n^2+1)j-3dn)a-d^2n(n^2-2)-dj=0.
\]
Reducing at $n=1$ and at $n=-1$ respectively yields
\[
w=\frac{3bd+2c+dj}{n-1}\in\mathbb Z,\qquad n+1\mid(2a-d)(a-d-j).
\]
Indeed $P(-1)=-(2a-d)(a-d-j)$. Set $M=2j-3d$, $X=2d^2-w$, $R=w-3d^2+dj$. The definition of $w$ gives $Ma=Xn+R$. Therefore
\[
\begin{aligned}
7d^2-4w&=2X(n+1)-M(2a-d),\\
2(j^2-dj+d^2-w)&=X(n+1)-M(a-d-j).
\end{aligned}
\]
Multiplying proves
\[
 n+1\mid 2(7d^2-4w)(j^2-dj+d^2-w).
\]

Suppose $n\ge1024d^8$. Then $a>8d^3$, $j\ge d^2$, and $8dj<n$. These inequalities follow from $n<a^2$, $aj=nd^2-c$ and $0<c<a$. Now
\[
0<(n-1)w\le(3d+2)a+dj.
\]
Since $a\le n-1$ and $dj<n-1$, integrality gives $w\le3d+2$. Using $w\ge1$ and $8dj<n$ in the same inequality gives $7n<8(3d+2)a+8\le42da$, hence $j\le6d^3$.

Both factors on the right of the divisibility are nonzero. For $d\ge3$ use $j\ge d^2$ and $w\le3d+2$. For $d=2$ only $w=7$ in the first factor needs further consideration. Then $(2j-6)a=n+2j-5$, $j\ge4$, and $7(n-1)\le8a+2j$ are incompatible for $n\ge1024$. For $d=1$ the second factor can vanish only for $(j,w)=(1,1)$ or $(2,3)$, both impossible by $Ma=Xn+R$. The absolute values of the factors without the initial $2$ are at most $13d^2$ and $37d^6$. Thus $n+1\le962d^8$, a contradiction.

## Exhaustive search for small gaps

[check_gap.py](check_gap.py) uses Python integers and the standard library. Run `python check_gap.py 40` in the output directory. For $d=1$ the program uses the Lean bound directly. For $d\ge2$ we have $M>0$. Without assuming $n\ge1024d^8$ we still have
\[
 j\ge d^2,\quad j<nd^2/a<ad^2,\qquad
 jw<\frac{d+2}{d+1}\,d^2(3d+2+d^3).
\]
The last estimate uses $(n-1)w<(3d+2)a+dj$ and $n\ge d+2$.

Substitute $a=(Xn+R)/M$ into $P(n)$, multiply by $M^2$, and cancel $n-1$. This gives a quadratic $G(n)=An^2+Bn+C$ with
\[
\begin{aligned}
A&=X^2+MjX-M^2d^2,\\
C&=R^2+Mj(dj-w),\\
B&=A+C-(7d^2-4w)(j^2-dj+d^2-w).
\end{aligned}
\]
Here $A,B,C$ are just quadratic coefficients. The program sieves $j$ by the necessary condition that $(B^2-4AC)/M^2$ is a square modulo each chosen modulus. It then tests the exact integer roots, including the linear case, recovers $a$ and checks the original inequalities and divisibilities. An identically zero polynomial would stop the computation with an error. None occurred.

The only triples that passed the divisor test for $1\le d\le40$ were as follows. The remainder in the last column rules out each triple.

| $n$ | $a$ | $b$ | $m=n^5-Da$ | $(m^7+1)\bmod(n^7+1)$ |
|---:|---:|---:|---:|---:|
| 35 | 17 | 11 | 27728 | 24440657265 |
| 63 | 27 | 25 | 231471 | 3374489449872 |
| 547 | 85 | 52 | 100125687 | 1607041128915070832 |

An independent loop over $n<600$ and $a,b$ in this gap range returned the same triples. This finite computation is outside Lean.

## A direct Lean proof for an existing step

[The step proof](oeis-a066023.R4.H1.R1.H1.R1.H2.lean) proves exactly `OMA.R_oeis_a066023_R4_H1_R1_H1_R1.H2` from [the merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/243900). The desk flagged this step as already settled by the [integral points on 405.e2](https://www.lmfdb.org/EllipticCurve/Q/405/e/2). The direct proof uses no elliptic-curve result. Its theorem named `OMA.solution` is for **this step only**.

The step includes $3\le d$, $d^2<a$, $d\mid n$ and $n+1\mid m+1,D$. Put $Q=a^2-ab+b^2$ and $Z=a(m-n)-b(n^3-2n-1)$. Then $n+1\mid Z$ and
\[
S\,Z/(n+1)=nQ-d^2n^2-(a^2-b^2).
\]
The right side has absolute value below $S$, so $Z=0$. It follows that
\[
 n^2m \equiv V=2n^5+n^4+n^3+1\pmod S.
\]
Write $F(t)=t^6-t^5+t^4-t^3+t^2-t+1$. The assumptions give $S\mid F(n)$. If $n^7+1\mid m^7+1$, then $DS$ divides $(n^2m)^7+1$. Since $n^2m+1=bD$ and $\gcd(b,S)=1$, we get $S\mid F(V)$. The polynomial identity in the Lean lemma `certificate` gives $S\mid1481494-2030n$. This nonzero linear expression has absolute value below $10n^2<S$ for $n\ge400$. A kernel computation for $11\le n<400$ bounds the gcd with $n^7+1$ by $10n^2$, except at $13$ and $34$. Neither admits $3\le d$, $d^2<n$, $d\mid n$.

The proof uses the signed polynomial from the project's fractional-case reduction and the residual cyclotomic argument of [PR 217272](https://github.com/lefttosolve2/open-math-agents/pull/217272). The check of the linear identity and the bounded gcd computation are included in the Lean file.

