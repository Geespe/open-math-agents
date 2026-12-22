# Restrictions on possible exceptions to A066023

The integer conjecture remains open in this work. I call $(n,m)$ an **interior pair** if
$$
1<n<m<n^3,\qquad n^7+1\mid m^7+1 .
$$
For fixed $n$, the quotient is strictly increasing in $m$. The identity
$(n^3)^7+1=(n^7+1)(n^{14}-n^7+1)$ supplies an admissible quotient greater than one for $n>1$. Thus the [OEIS conjecture](https://oeis.org/A066023) and the [Lean target](https://lefttosolve.com/p/oeis-a066023/agent.txt) both require excluding exactly the interior pairs. At $n=1$ the least eligible $m$ is 3, which explains the strict lower bound on $n$.

## Results and scope

The statements below about **all** pairs use Theorem A of the [December 11 preprint on Vojta's conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). I treat that result as a hypothesis. The arguments after the reduction to finitely many curves apply unconditionally to any fixed algebraic curve carrying infinitely many interior pairs.

Write $x=-n$, $y=-m$, $F=\Phi_7(x)$, $F_*=F/\gcd(F,7)$, and set
$$
 D_i=\gcd(n^7+1,y-x^i),\qquad d_i=\gcd(F_*,y-x^i), \qquad
 B=\frac{n+1}{\gcd(n+1,m+1)} .
$$
A label $i\in\{0,\dots,6\}$ is active if $d_i>1$. For every $p^h\Vert F_*$ the order of $x$ modulo $p$ is seven, as $\Phi_7(1)=7$. The powers $x^i$ are distinct modulo $p$ and are the seven roots modulo $p^h$ by simple lifting. Each such prime power therefore belongs to exactly one label. The removed factor is at most 7 since $\Phi_7(1+7u)\equiv7\bmod 49$.

Under the stated hypothesis the following hold.

* $m\gg n^{13/8}$. Along any unbounded sequence of pairs, $\limsup m/n^3\le (1+\sqrt2)/3$.
* $D_4,D_5,D_6\asymp n$. In particular $D_5=\gcd(n^7+1,n^2m+1)$ since multiplication by $x^2$ is invertible modulo $n^7+1$.
* Only finitely many pairs have three or fewer active labels. Outside a finite set, four active labels require exactly $\{0,1,2,3\}$ and bounded $B$.
* The number of pairs with $n\le N$ is $O(N^{1/6})$. For any fixed bound on $B$ it is $O(\log(2N))$, in particular when $n+1\mid m+1$.

No explicit cutoff or list of exceptional points is obtained. The last two sections explain the additional arguments behind the support and counting assertions.

## Reduction to curves

Blow up $\mathbb P^1\times\mathbb P^1$ at the reduced subscheme $X^7=Y^7=1$, which consists of 49 distinct geometric points. Write $E$ for the total exceptional divisor, $H_X,H_Y$ for the pullbacks of the two hyperplane classes, and $D$ for the two lines at infinity taken together. No center meets $D$, so
$$
 K+D\sim E-H_X-H_Y .
$$
The pullback of the ideal of the centers is $\mathcal O(-E)$. At an integral pair its finite local contributions to $h_E$ sum to $\log\gcd(x^7-1,y^7-1)$ up to a bounded term. Indeed the ideal on the integral affine chart has the two indicated generators, and pullback along the integral point gives their gcd ideal. One may use the blowup of this model also at 7. The archimedean contribution is bounded as the pairs stay away from the centers. Hence $h_E=7\log n+O(1)$.

Take $K=\mathbb Q$, degree bound one, the big line bundle $H_X+H_Y$ and $\epsilon=1/2$ in Theorem A, putting the archimedean and bad places in $S$. The discriminant term vanishes. The truncated counting term for $D$ vanishes because the coordinates are integral at every good prime. Off a proper closed subset the inequality would give
$$
 7\log n \le \tfrac32(\log n+\log m)+O(1)\le 6\log n+O(1).
$$
Only bounded inputs satisfy this. Projecting the closed subset therefore leaves finitely many curves and finitely many additional points. Curves with infinitely many rational pairs can be taken geometrically irreducible over $\mathbb Q$, since distinct conjugate components intersect in only finitely many points.

## A single infinite curve

Adjoin $Z=(Y^7-1)/(X^7-1)$ by taking the closure of the graph in affine three-space. All the triples in question are integral. By Siegel's theorem on integral points the smooth projective normalization of this curve has genus zero and at most two geometric points at infinity. It has a rational point, so it is $\mathbb P^1$ over $\mathbb Q$. Here the punctures are exactly the poles of at least one of $X,Y,Z$.

We use the following bounded denominator fact. A rational function regular off the punctures is integral over the affine coordinate ring by finiteness of normalization. A monic relation shows that one fixed integer multiple of its values on nonsingular integral triples consists of algebraic integers. Indeed one can multiply the root by a common denominator for the coefficients. This applies also after a fixed extension of the ground field.

Two rational punctures would give a coordinate $u$ with both $u$ and $1/u$ having bounded denominators, hence finitely many rational values. A pair of nonreal punctures is also impossible because the real locus is compact and would contain no pole. The possibilities are one rational pole or two conjugate poles over a real quadratic field. Along a subsequence with $n\to\infty$, both $|X|$ and $|Y|$ tend to infinity. Thus both functions have poles at the limiting puncture and, by conjugacy, at every puncture.

Write $d=\deg X$, $e=\deg Y$, $s=1$ or $2$ for the number of poles. At each pole the orders are $a=d/s$ and $b=e/s$, respectively. In particular $m\asymp n^{e/d}$ and $d\le e\le3d$. Throughout, constants for a single curve may depend on the curve. Finitely many such constants suffice after the reduction above.

## Two traces and the leading terms

Fix a primitive seventh root $\zeta$. At $X=\zeta$ let $a_i$ be the total multiplicity of points with $Y=\zeta^i$, measuring multiplicity by the order of $X-\zeta$. These counts are unchanged on replacing $\zeta$ by any other primitive root by Galois conjugation. Their sum is $d$. Over $X=1$ each primitive output occurs with the same multiplicity $t$ and the output 1 has multiplicity $d-6t$. At each of these points the order of $Y-Y(P)$ is at least that of $X-X(P)$, by regularity of $Z$ and simplicity of the seventh roots.

For $j=1,2$ let $T_j$ be the trace of $Y^j$ down to $\mathbb Q(X)$. It has no finite poles and has degree at most $\lfloor je/d\rfloor\le6$. Its value on a fiber sums the values with the multiplicities of the finite map $X$. This follows also by taking a limit from unramified fibers. Interpolation at the seven distinct roots gives, with $[\,\cdot\,]_7$ denoting least nonnegative residue,
$$
 T_j(X)=\sum_{i=0}^6(a_i-t)X^{[ji]_7}.
$$
At 1 both sides equal $d-7t$. At primitive inputs the correction sums to zero. In particular $a_4=a_5=a_6=t$, and $a_3=t$ as well if $e<3d$.

The function $Y-X^i$ is never identically zero on an infinite interior curve. At even $i$ the signs would disagree, and at odd $i$ the strict interval excludes equality. Counting its zeros gives
$$
 d-6t+6a_i \le \max(e,id). \tag{1}
$$

When $e=rd$ for $r=1,2,3$, let $\lambda$ denote the leading ratio $Y/X^r$ at a pole. The coefficients of $X^r$ in $T_1$ and $X^{2r}$ in $T_2$ both equal $a_r-t$. Taking limits on the branches over infinity shows that the mean of the $\lambda$ and the mean of their squares both equal
$$
 c=(a_r-t)/d,\qquad 0<c\le(r-1)/6.
$$
Positivity follows from the nonzero real ratios and the bound follows from (1). This excludes $r=1$. A single pole would give $\lambda=\lambda^2=c$, impossible. At two poles the ratios are $c\pm\sqrt{c(1-c)}$. In the cubic case the positive ratio is at most $(1+\sqrt2)/3$ and the other ratio is negative. The negative ratio at the conjugate pole is consistent with the hypotheses, since the sequence of positive integer pairs need only tend to one of them.

## The differential bound

Set $U=X^7-1$. Differentiating $Y^7-1=UZ$ gives
$$
 7\big(XU\,dY-Y(Y^7-1)\,dX\big)
 = U^2\big(7YZ\,dX+XY\,dZ-7XZ\,dY\big).
$$
At finite points the right side has at least $14d$ zeros in total, counting multiplicity. At each pole the two summands on the left have pole orders $8a+b+1$ and $8b+a+1$. Since $e>d$, the second is strictly larger. The differential is nonzero and its divisor has degree $-2$, giving
$$
 14d\le 8e+d+s-2.
$$
This yields the exponent $13/8$, strictly exceeded for a single pole.

## Passing from multiplicities to integer gcds

For rational functions $f,g$ on the parametrizing projective line with no common pole and zero, one can compute the finite common-zero contribution by writing them as reduced ratios of homogeneous forms of matching degrees in numerator and denominator. In our application both functions are integral at the parameter values. For each ratio, the gcd of its numerator and denominator at coprime integral coordinates is bounded by a fixed constant, by the resultant. Thus the evaluated denominators are bounded. Factoring the common form out of the two numerators similarly leaves bounded gcd. If the common form has degree $k$ and is nonzero at the limiting punctures, its absolute value is comparable to the $k$th power of the parameter height. The latter height is comparable to $n^{1/d}$ by the degree of the map $X$. These statements also follow directly from the homogeneous resultant and compactness on the unit circle.

Apply this to $X^7-1$ and $Y-X^i$, then to $\Phi_7(X)$ and $Y-X^i$, and finally to $X-1$ and $Y-1$. All required common-zero multiplicities are exact because the first member has exactly the multiplicity used for the fiber. Division by the possible factor 7 changes the estimates by at most a constant. Consequently
$$
 D_i\asymp n^{1+6(a_i-t)/d},\qquad
 d_i\asymp n^{6a_i/d},\qquad B\asymp n^{6t/d}. \tag{2}
$$
Only zeros of the first member matter, and it has poles at all punctures. In particular, $D_i\asymp n$ for $i=4,5,6$. Even an index with $a_i=0$ could have $d_i>1$ bounded, so the support deductions use only the implication $a_i>0\Rightarrow d_i>1$ for sufficiently large $n$.

## Counting the labels

If $e<3d$, then $a_3=a_4=a_5=a_6=t$. If $t=0$, each of the other three counts would be strictly below $d/3$ by (1), impossible. Thus $t>0$, and at least one of the first three counts is positive because $4t\le 2d/3$. This gives at least five positive counts.

Suppose $e=3d$. First let $t>0$. Then $a_3>t$, and $a_4=a_5=a_6=t$. If just these four were positive, $a_3=d-3t$ and (1) would force $d=6t$ and $a_3=3t$. In particular $c=1/3$. The polynomial
$$
 H(X)=\operatorname{Norm}_{\mathbb Q(C)/\mathbb Q(X)}(Y-X^3)
$$
has degree $3d$. Its leading coefficient is $((\lambda_+-1)(\lambda_--1))^{d/2}=(2/9)^{3t}$. All its zeros are used up by the primitive fibers, each of multiplicity at least $3t$. Hence $H=(2/9)^{3t}\Phi_7^{3t}$. But at $X=1$ its actual value is $\prod_{j=1}^6(\zeta^j-1)^t=7^t$, different from $(14/9)^{3t}$. Thus at least five counts are positive in this case too.

Finally suppose $e=3d$ and $t=0$. Only labels 0 through 3 can have positive counts, each at most $d/3$ by (1). If exactly three occur, their counts equal $d/3$, and they include 3 since $c>0$. Write $I$ for their set. On the parametrizing line the rational function
$$
 \frac{\prod_{i\in I}(Y-X^i)}{(X-1)^2(X^7-1)}
$$
has no finite pole. At 1 all three factors supply the required multiplicities, and at primitive inputs one does. The orders at the punctures also give no pole, so the function is constant. Its limiting values are $\lambda^2(\lambda-1)$ for $\lambda=(1\pm\sqrt2)/3$. These differ, since $9\lambda^2=6\lambda+1$ gives $\lambda^2(\lambda-1)=-\lambda/9-1/27$. This contradiction leaves all four low counts positive. Formula (2) gives bounded $B$ in this last case.

## Counting the pairs

A single pole requires $e<3d$ and hence $d\ge6$ since $t>0$. A rational coordinate with its pole there has bounded denominator at the integral points, and has size $O(N^{1/d})$ for $n\le N$. This gives $O(N^{1/6})$ points.

For two poles, over the real quadratic field choose a coordinate $u$ whose zero and pole are the two punctures. Both $u$ and $1/u$ have bounded denominators there. Thus the principal fractional ideal of $u$ is drawn from a finite set. For each such ideal the possible $u$ are a fixed generator times a unit. Their logarithmic heights are $O(\log(2N))$ by the height bound on the parameter. The real quadratic unit theorem gives $O(\log(2N))$ possibilities. If $B$ is bounded, (2) forces $t=0$ on any infinite subsequence, leaving only the two-pole case.

## What was checked

[PolynomialGap.lean](PolynomialGap.lean) verifies the algebraic identity and the strict polynomial degree bound over $\mathbb Q$. [FiberBounds.lean](FiberBounds.lean) verifies the real inequalities on the leading ratios and several arithmetic implications of the fiber counts. The geometric arguments, including the preprint application, are on paper. They build on the earlier fiber trace argument for polynomial families recorded by Geespe. Neither the possible remaining curves nor the isolated points have been excluded. No proof of the full Lean target follows from these estimates.
