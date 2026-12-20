# A066023 and the four triples of low labels

This is a partial result for [A066023](https://oeis.org/A066023). It does not settle the conjecture. The finiteness argument here uses Faltings' theorem and is independent of the preprint used in [CurveBounds.md](CurveBounds.md).

Write $F(n)=\Phi_{14}(n)=n^6-n^5+n^4-n^3+n^2-n+1$ and $N=n+1$. Consider
$$
1<n<m<n^3,\quad n^7+1\mid m^7+1,\qquad T=\frac{m+1}{N}=\frac{a}{b}
$$
in lowest terms. Then $1<T<n^2-n+1$. Put $Q=F/\gcd(F,7)$ and let $s_0=0$, $s_1=1$, $s_2=1-n$, $s_3=n^2-n+1$.

Every prime power $p^h\Vert Q$ selects exactly one label $i$ between 0 and 6 by $-m\equiv(-n)^i\pmod{p^h}$. Indeed $-n$ has order seven modulo $p$ because $p\ne7$ and $\Phi_7(1)=7$. Its powers give all the roots of $X^7=1$ modulo $p^h$ by simple lifting. Call a label active if it is selected. Since $F\equiv7\pmod N$ and $7\mid F$ implies $7\mid N$ and $F\equiv7\pmod{49}$, $Q$ is coprime to $N$. For a triple $I\subset\{0,1,2,3\}$, all active labels belong to $I$ exactly when
$$
 Q\mid\prod_{i\in I}(a-bs_i).
$$
Indeed $m+(-n)^i=(N/b)(a-bs_i)$ and two distinct labels cannot agree even modulo $p$. The divisibility is equivalent to $F\mid 7\prod_{i\in I}(a-bs_i)$.

## The integral slope

**Theorem.** If $b=1$ and all active labels belong to one of these four triples, that triple must be $\{0,1,2\}$ and
$$
 \boxed{7T(T-1)(T+n-1)=6F(n).} \tag{1}
$$
Conversely, any integers $n>1$ and $1<T\le n^2-n$ satisfying (1) produce a counterexample $m=NT-1$. No such solution has $N\mid T-3$.

Write $x=T,\ y=T-1,\ z=T+n-1,\ w=n^2-n+1-T$. All are positive. Since $x+w=n^2-n+1$,
$$
 xyz<(x+w)^2n^2<F,\qquad 4xzw\le(x+w)^2n^2<F .
$$
The last strict inequality follows by expanding $F-(n^2-n+1)^2n^2$ in powers of $n-2$, with coefficients $7,27,38,25,8,1$ in ascending order. The product $xzw$ dominates all the triples containing $w$.

For the chosen product $P$ we have $F\mid 7P$ and $0<P<F$. Hence $7\mid F$ and $7\mid N$. Write $F=7Q$ and $P=kQ$ where $1\le k\le6$. Every divisor of $Q$ is $1\bmod 7$ by the prime order calculation. Distribute the prime factors of $k$ and $Q$ among the three factors of $P$. Each factor has least residue modulo 7 equal to its part of $k$, since this part is in $[1,6]$. The product of the three least residues is therefore exactly $k$.

For a triple containing $w$, the size bound gives $k<7/4$, hence $k=1$. This would require at least two of $x,y,z$ to equal 1 modulo 7, whereas their residues are consecutive and distinct. For $xyz$ the three residues must be positive, consecutive and decreasing. Their product is at most six, so they are $3,2,1$ and $k=6$.

For the converse, (1) implies $7\mid N$. There is an integral polynomial $R$ such that
$$
 F(m)=F(n)\big(1-(m-n)(n^4+n^2+1)\big)+(m-n)(m+n^2)R(n,m).
$$
The explicit $R$ and identity appear in [LowTriples.lean](LowTriples.lean). Now $T(m-n)(m+n^2)=N^2T(T-1)(T+n-1)$ is a multiple of $F(n)$ by (1). Thus $F(n)\mid T F(m)$, giving $n^7+1\mid m^7+1$. The bounds on $T$ ensure $n<m<n^3$, so the defining infimum is strictly below $n^3$.

## An additional obstruction at the linear factor

Put $u=T-3$, $A=\gcd(N,u)$, $C=N/A$ and $K=11u+24N$. Expanding (1) gives
$$
 K=N^2(6N^4/7-6N^3+18N^2-30N+30)-5uN-u^2(N+6+u).
$$
Thus $A^2\mid K$. For $n\ge10$,
$$
 10N^2<K<11N^2.
$$
The upper bound follows from $T\le n^2-n$. For the lower bound put $U=10n^2-4n+19$. The coefficients of $6\cdot11^3F-7U(U-11)(U+11(n-1))$ in ascending powers of $n-10$ are
$$
108867814,\ 169179054,\ 66499422,\ 11875480,\ 1100986,\ 51874,\ 986 .
$$
Consequently $11T>U$. These inequalities exclude $A=N$. For $1<n<10$ the condition $7\mid N$ leaves $n=6$, where $N\mid u$ would give $T=3,10,17,24$, all excluded by substitution.

In fact $C>1$ divides $T^2+2$. To see this, reduce (1) after division by 7 modulo $N$, using $F/7\equiv1\bmod N$. We get $N\mid (T-3)(T^2+2)$ and cancel the gcd. The residue argument also shows $T=3q_0$ with $q_0\mid Q$. Thus $T$ is odd, as $F$ is always odd. Every prime divisor of $C$ is consequently $1$ or $3$ modulo 8 by the quadratic character of $-2$. This excludes, for example, every $N$ whose odd prime divisors are all $5$ or $7$ modulo 8 from this triple case.

There is an elementary quantitative restriction for $n\ge10$. Put $\theta=(6/7)^{1/3}$ and $\alpha=11\theta$. From $(n^2-n)^3<F<n^6$ and (1) we obtain $\theta(n^2-n)<T+n-1$ and $T<\theta n^2+1$. Substitution gives $|K/N^2-\alpha|<20/N$. Write $K/N^2=j/C^2$ with $j$ integral. Cubing, using that $\alpha$ is irrational and both numbers are between 10 and 11, gives
$$
 \frac{1}{7C^6}\le \left|\frac{j^3}{C^6}-\frac{6\cdot11^3}{7}\right|
 <\frac{3\cdot11^2\cdot20}{N}.
$$
In particular $C^6>N/50820$.

## Exact finite check

In the integral case $x,y,z$ have the forms $3q_0,2q_1,q_2$ respectively, with each $q_i$ an odd divisor of $Q$. In particular $n=z-y$ is odd, so $14\mid n+1$.

[check_low_range.py](check_low_range.py) verifies that (1) has no admissible solution for $1<n\le 10^{10}$. It writes $n=14r-1$ and considers all 714,285,714 positive $r$ in range. For primes below 400 other than 2, 3 and 7 it tests whether (1) has any residue $T$ modulo the prime. Each resulting mask repeats with period $p$ in $r$. Sieve blocks can stop early because all surviving inputs are checked by exact integer binary search, using strict monotonicity on $2\le T\le n^2-n$. The run needed 577 such searches and found no solution. This computation applies to the integral slope with active labels in one of the four specified triples. It does not verify the entire OEIS conjecture over that interval.

## Bounded denominators and bounded remaining factors

**Theorem.** For a triple $I\subset\{0,1,2,3\}$, write $R$ for the product of the prime powers exactly dividing $Q$ whose labels are outside $I$. For every fixed $B$, only finitely many interior pairs have both $b\le B$ and $R\le B$. This includes the case of bounded denominators and all active labels in $I$, where $R=1$.

Indeed there is a nonzero rational number $c$ with
$$
 P_I(n,T)=\prod_{i\in I}(T-s_i(n))-cF(n)=0,\qquad 7Rb^3 c\in\mathbb Z.
$$
The integrality follows because $Q/R$ divides the product of the three $a-bs_i$. All the differences $T-s_i$ have absolute value at most $n^2$ and $F(n)>n^6/2$, so $|c|<2$. Only finitely many $c$ are possible.

For **every** nonzero rational $c$ the smooth projective model of this cubic cover of the $n$-line has genus four. Here are details of the discriminant calculation, whose finite polynomial steps are checked by [check_discriminants.py](check_discriminants.py).

Let $D=\operatorname{disc}_T(P_I)$, $R=\operatorname{Res}_n(D,\partial_nD)$, initially treating $c$ as a variable. The degree of $D$ in $n$ is 12. Its leading coefficient is $-27c^2$ if $3\notin I$ and $-c(27c+4)$ otherwise. Divide $R$ by $c^h$ and also by $27c+4$ when $3\in I$, taking $h$ from the table. After removing the integer content the resulting polynomial has leading coefficient prime to 11 and no root modulo 11. A rational zero would reduce to a root there by the rational root theorem.

| $I$ | $h$ |
|---|---:|
| $0,1,2$ | 16 |
| $0,1,3$ | 8 |
| $0,2,3$ | 8 |
| $1,2,3$ | 15 |

Thus for allowed $c$ the discriminant has degree 12 and is squarefree, except possibly when $3\in I$ and $c=-4/27$. In those three specializations direct gcd computation gives a squarefree polynomial of degree 11.

The monic cubic is irreducible over $\mathbb Q(n)$. Otherwise it has a root in $\mathbb Q[n]$ of degree at most two by comparing degrees. Its three differences from $s_i$ would then multiply to the irreducible polynomial $F$ up to a nonzero rational constant, although each difference has degree at most two. Geometric reducibility would give either a unique linear factor, which would descend to $\mathbb Q(n)$, or a complete splitting over $\overline{\mathbb Q}(n)$, which would make the discriminant a square. Both are impossible.

Every simple finite discriminant zero gives one simple branch point. This follows from the discriminant-index formula, since an index contribution would be a square, and ramification in characteristic zero is tame. At infinity there is no ramification in degree 12, by substituting $v=T/n^2$ and $z=1/n$ and observing that the specialized monic cubic in $v$ has nonzero discriminant. In degree 11 the transformed discriminant $z^{12}D(1/z)$ has a simple zero at zero. Either way the total ramification is 12. Riemann–Hurwitz gives $2g-2=-6+12$, hence $g=4$. Faltings' theorem gives finitely many rational points on each curve, proving the claim.

## Verification and remaining gap

The Lean 4.33.1 file checks the size and residue argument from the four product divisibilities, the converse down to the exact OEIS infimum, the lifted congruence, and the exclusion of $N\mid T-3$. Its three reported theorems use only `propext`, `Classical.choice` and `Quot.sound`. The translation from labels to products, the prime restriction on $C$, the quantitative estimate for $C$, and the genus argument are on paper. The Python certificate uses exact integer, rational and finite-field arithmetic in SymPy.

The genus calculation does not enumerate the rational points, even for (1). The low triples also omit triples involving higher labels, larger supports, and the uniform treatment of unbounded denominators. A proof of the conjecture must exclude all interior pairs.
