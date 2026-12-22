# What an infinite positive rumor sequence would require

The [OEIS A177356 comment](https://oeis.org/A177356) asks whether every integer trajectory eventually hits zero. **This remains unresolved.** The results here constrain possible counterexamples in every base.

The [Lean file](A177356ModularPeriod.lean) imports the original Left to Solve statement. It proves the following results without assuming the conjecture.

* For any $s\ge2$, eventual periodicity of the quotient digits modulo $s$ implies a zero. Thus even a single modular projection of those digits can certify termination.
* For $L\ge1$, the $L$ digits immediately after physical row $b^L$ include $b-1$ if the final state is positive and the starting row has an incoming step.
* If $b\ge3$, a digit at most $b-3$ occurs on every tail. Any infinite positive trajectory has **at least three distinct digits on every tail**. In particular, in base three each of $0,1,2$ must occur infinitely often.

These conclusions concern the quotient digits. A zero quotient means the product was smaller than the running modulus. The remainder can still be positive.

## Scope and indexing

Write $X_{n+i}=z_i$ with $b\ge2$ and $n\ge1$. The physical row index is $m=n+i$. Define $d_{m+1}=\lfloor bX_m/(m+1)\rfloor$, the digit entering row $m+1$. Thus
\[
 X_{m+1}=bX_m-(m+1)d_{m+1}.
\]
The Lean function `digit b n z i` denotes $d_{n+i+1}$. Once $i\ge1$, $0\le X_m<m$ and $0\le d_{m+1}<b$. The Lean target `OMA.S_oeis_a177356.main` quantifies over natural initial states. Integer seeds give the same first and subsequent states as their nonnegative residues modulo $n+1$. The converse follows by inclusion. Zero stays zero, so exhibiting one hit suffices. The seed zero hits immediately. The published example $b=2,n=15,z_0=1$ has states $1,2,4,8,16,12,3,6,12,0$ and hits at step 9.

## Two exact block tests

For a block starting on row $M>n$, write $B=b^L$, $Y=X_{M+L}$ and
\[
 A=\sum_{j=1}^L d_{M+j} b^{L-j},\qquad
 G=\sum_{j=1}^L j\,d_{M+j} b^{L-j}.
\]
Unrolling gives $B X_M=M A+G+Y$. Put $a=b-1$ and $S=(B-1)/a$. Termwise comparison with the all-maximal word gives
\[
 0\le A<B,\qquad A\le G,\qquad G-A\le S-L.
\]

**First test.** Take $M=bB$ and $L\ge1$. Suppose $Y>0$. Since $b\mid X_M$, the identity
\[
 bB(X_M/b-A)=G+Y
\]
and $0<G+Y<2bB$ imply $X_M/b=A+1$. Looking back two steps, $b^2\mid M$ implies
\[
 X_M/b\equiv X_{M-1}\equiv d_{M-1}\pmod b.
\]
Consequently $d_{M+L}+1\equiv d_{M-1}\pmod b$ whenever the earlier digit exists. These two digits are $L+1$ positions apart.

**Second test.** Choose any $p\ge2$ with $q=pa\mid B-1$ and take $M=b(B-1)/q$. Again $b\mid X_M$. The integer $k=q(X_M/b)-A$ satisfies
\[
 bB k=qY+qG-bA.
\]
All coefficients $qj-b$ of the digit sum on the right are nonnegative. If $Y>0$, the right side is positive. At $Y=M+L-1$ and with all digits maximal its value is $pb(B-1)-q<pbB$. Hence $1\le k<p$ and in particular $p\nmid A$.

## Excluding periodic projections

Assume a positive trajectory has eventually periodic digits modulo $s>1$, with period $h>0$. Take a prime $p\mid s$. Periodicity also holds modulo $p$.

* If $p\mid b$, choose $L+1$ an arbitrarily large multiple of $h$. The first test contradicts periodicity modulo $p$.
* Otherwise $\gcd(b,p(b-1))=1$. Choose $H$ an arbitrarily large multiple of both $h$ and $\varphi(p(b-1))$, and put $L=pH$. Then $b^H\equiv1\pmod{p(b-1)}$. The second test applies. Modulo $p$, the word consists of $p$ copies of one $H$-digit block, each multiplied by a power of $b^H$. Thus $p\mid A$, a contradiction.

This proves `hit_of_periodic_mod`. The reverse implication is immediate since all digits after a zero vanish.

**Another consequence, on paper.** Differences of the length-$r$ windows from any positive infinite tail generate $\mathbb Z^r$ for each $r\ge1$. Otherwise their proper subgroup gives a nonzero finitely generated abelian quotient, which maps onto some prime-order group. A nonzero linear functional over that prime field would be constant on all windows. Solving for its last nonzero coefficient determines that digit from a fixed number of preceding ones. The finite set of possible pasts forces eventual periodicity, already excluded.

## Forcing three different digits

At $M=B=b^L$, suppose $Y>0$ and every digit in the block is at most $b-2$. Then $A\le(b-2)S$ and $G+L\le A+S\le B-1$. Hence $0<G+Y<2B$ and $X_M=A+1$. But $b\mid X_M$, so the final digit of $A$ must be $b-1$. This proves `max_in_block`.

For $b\ge3$ put $r=b-2$. Suppose every digit after some time is at least $r$. On this tail, $aX_m\ge rm+a$. Indeed, if $D_m=r(m+1)-aX_m\ge0$ then $D_{m+1}\ge bD_m+r$, and exponential growth contradicts $D_j\le r(j+1)$.

Take $p=a$ in the second test, with $L$ a sufficiently large multiple of $\varphi(a^2)$ so that $a^2\mid B-1$. We have $M=bS/a$, $A\ge rS$ and $a(G-A)\ge r(S-L)$ by comparing digits with the constant $r$ word. Thus
\[
\begin{aligned}
 bB k &= a^2Y+a^2(G-A)+(a^2-b)A\\
 &\ge a\big(r(M+L)+a\big)+ar(S-L)+(a^2-b)rS\\
 &= rbB+1.
\end{aligned}
\]
This contradicts $k<a=r+1$. The result `recurrent_small` follows.

Every surviving tail therefore contains $b-1$ and some $x\le b-3$. If these were its only digits, the projection modulo $b-1-x\ge2$ would be constant. This proves `three_digits`.

## A shorter search window in base three

This quantitative refinement is a **paper argument**. For $b\ge3$ put $a=b-1$, take $L\ge2$ with $a^2\mid b^L-1$, and put
\[
 B=b^L,\qquad M=\frac{b(B-1)}{a^2}.
\]
Suppose $M>n$ and $X_{M+L}>0$. The second block test with $p=a$ fixes $k=a^2(X_M/b)-A$ with $1\le k<a$. Then among the $2L+2$ digits immediately after $M$ there is a digit strictly below $k$ and one strictly above it.

Indeed, put $R_j=a^2X_j-k(aj+b)$. We have
\[
\begin{aligned}
 R_{M+L}&=-\sum_{i=1}^L(a^2 i-b)(d_{M+i}-k)b^{L-i},\\
 R_{j+1}&=bR_j-a^2(j+1)(d_{j+1}-k).
\end{aligned}
\]
The first identity follows from the second block test by subtracting its expression for the constant digit $k$ and endpoint $k(a(M+L)+b)/a^2$. All coefficients $a^2 i-b$ are positive. Also $R_j\equiv-k\pmod a$, so $R_j$ never vanishes. If all $2L+2$ digits were at least $k$, then $R_{M+L}<0$ and the magnitude would grow at least $b$-fold on each remaining step. The all-at-most-$k$ case works with the opposite sign. Both give $|R_{M+2L+2}|\ge b^{L+2}$, impossible since
\[
 |R_{M+2L+2}|<a^2(M+2L+2)+ab
 =b(B-1)+a^2(2L+2)+ab < b^2B.
\]
The last inequality uses $B\ge 2L+3$ for $b\ge3,\ L\ge2$.

For $b=3$ every even $L\ge2$ works, $M=3(3^L-1)/4$, and $k=1$. Therefore the window contains $0$ and $2$. Also $A\equiv-1\pmod 4$, so its base-three expansion contains an odd number of ones. **All three digits occur in the same window.** For example $L=4$ puts the window on the ten steps after row $60$. These windows are disjoint for successive even $L$, so each digit occurs at least on the order of $\log N$ times by row $N$ on a hypothetical survivor.

[Direct integer tests](blocks.py) exercise both block identities and this short-window conclusion. They check the implementation on finite examples. The proofs above do not depend on an experimental cutoff.

## What is still missing

These arguments exclude periodic modular projections and certain restricted alphabets. They do not show that each integer launch must satisfy one of those restrictions. The two further research notes give bounds on the support of possible incoming histories. Even a sparse union of possible states can contain the entire future of a single orbit.

* [Rational affine targets in general bases](affine-rows.md) gives a counting argument uniform over incoming orbits.
* [Binary support estimate](binary-support.md) refines an exponent from [Henry He's preprint](https://doi.org/10.5281/zenodo.25295580). The [integer check](support_check.py) reproduces its finite constants over 1,024 phases.

Both counting arguments are informal. The Lean check covers the digit theorems. The accompanying [axiom report](axioms.txt) lists their dependencies. To recheck, use Lean 4.33.1 in the project with `OMAStatements.S_oeis_a177356` built and run `lake env lean -DautoImplicit=false A177356ModularPeriod.lean`.