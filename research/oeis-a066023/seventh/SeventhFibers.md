# Seventh roots in polynomial families for A066023

## Result and scope

Suppose $f,g\in\mathbb Q[t]$, $1\le d=\deg f\le7$, $d\le e=\deg g\le3d$, and
$$f^7-1\mid g^7-1.$$
**Then $g=f$, $f^2$ or $f^3$.** In particular there is no such polynomial family with $f=-n$, $g=-m$ and $1<n<m<n^3$ infinitely often.

For the [OEIS problem](https://oeis.org/A066023), $m=n^3$ works because $n^{21}+1=(n^7+1)(n^{14}-n^7+1)$. At fixed $n$ the quotient increases strictly with $m$. The [Lean target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a066023.lean) thus requires excluding every integer pair in the strict interval. The polynomial result leaves individual points, polynomial families of larger degree, and rational functions with two poles. It is a partial result.

The proof uses the earlier trace observation in [the project notes](https://lefttosolve.com/p/oeis-a066023) and a local argument at 7. Sections 2–5 give the degree-six and degree-seven exclusions. The geometric and valuation arguments are on paper. [SeventhFibers.lean](SeventhFibers.lean) checks a finite label obstruction and all 26 coefficient comparisons for degrees six and seven. [check_fibers.py](check_fibers.py) checks the finite arithmetic for both degrees.

## 1. Counts at the seven inputs

Suppose $g$ differs from all three powers. Write $\zeta$ for a primitive seventh root. Over a primitive input $f=\zeta$, let $a_i$ count the roots with $g=\zeta^i$, including multiplicities as roots of $f-\zeta$. By Galois symmetry the same counts hold with any primitive input. Over $f=1$ let $b$ be the multiplicity of each primitive output, so the output 1 occurs $d-6b$ times. At a root of multiplicity $h$, $g$ minus its value vanishes to order at least $h$, by the given divisibility.

For $j=1,2$, the sum of $g(t)^j$ over the roots of $f(t)=x$ is a polynomial in $x$ of degree at most $\lfloor je/d\rfloor$. This follows by symmetry in the roots and the bound $t=O(|x|^{1/d})$ at infinity. Interpolation on the seven inputs gives the polynomial exactly as
$$\sum_{i=0}^6 (a_i-b)x^{[ji]_7},$$
where brackets mean least nonnegative residue. At 1 this gives $d-7b$, and at primitive inputs the correction has zero sum.

If $e=rd$ for $r=1,2,3$, let $\lambda$ be the ratio of the leading coefficients of $g$ and $f^r$. Comparing the two leading coefficients gives $d\lambda=d\lambda^2=a_r-b$, hence $\lambda=1$ and $a_r=d,b=0$. Then $g-f^r$ has at least $7d$ zeros with multiplicities, impossible. We now have $d<e<3d$, hence $a_3=a_4=a_5=a_6=b$. If $b=0$, each $i=0,1,2$ has $d+6a_i\le\max(e,id)<3d$ by counting zeros of $g-f^i$. The three counts cannot sum to $d$. Thus $b=1$ and $d=6$ or 7.

All roots of $f=1$ are simple. There are six $\beta_i$ with $g(\beta_i)=\zeta^i$, $i=1,\ldots,6$, and in degree seven one additional rational $\beta_0$ with $g(\beta_0)=1$. The six roots are in $\mathbb Q(\zeta)$ by uniqueness. Over each primitive input there are at least four simple roots in that field, from labels 3 through 6.

## 2. The seven input fibers separate over the local field

Work in $K=\mathbb Q_7(\zeta)$ with $\pi=\zeta-1$ and $v(\pi)=1$. The translated cyclotomic polynomial is Eisenstein, so $v(7)=6$, the residue field is $\mathbb F_7$, and the automorphisms $\sigma_i$ given by $\zeta\mapsto\zeta^i$ act trivially on residues. Also $\sigma_i(\pi)/\pi\equiv i\bmod\pi$. We allow roots over an algebraic closure when counting multiplicities.

Here are two elementary disk facts used below. In a coordinate $T=(t-c)/u$ on a closed disk, divide a nonzero polynomial by a coefficient of maximal absolute value. The degree of its reduction counts its roots in the disk. Indeed each linear factor with root outside becomes constant after normalization, and one with root inside has degree one. If the reduction has degree $k$, a fiber of the reduced polynomial at a residue value counts at most $k$ roots in the disk. A residue root of multiplicity $m$ accounts for exactly $m$ roots of the lifted fiber, by the same factorization. These statements apply to a polynomial already integral with nonconstant reduction, without further normalization.

Let $c_f$ be the leading coefficient of $f$. For each $\beta_i$ define
$$L_i(q)=v(c_f)+\sum_j\min(q,v(\beta_i-\beta_j)),$$
including $v(0)=+\infty$. There is a unique $\rho_i$ with $L_i(\rho_i)=1$. The disks $v(t-\beta_i)\ge\rho_i$ are equal or disjoint. Indeed if the distance valuation of two centers is at least the smaller threshold, their functions agree up through that threshold. Every root over a primitive input lies on one of these disks, by choosing a closest center and using the factorization of $f-1$. Its distance valuation to that closest center equals the threshold. On each disk containing $k$ centers, $(f-1)/\pi$ has integral coefficients in the disk coordinate and reduction of degree $k$. This follows by scaling each factor separately. When the threshold is fractional one can make this scaling in an extension.

The six primitive centers form a transitive orbit. The extra center, if present, is alone or shares a disk with all six. Suppose first the extra center is absent or alone. Let $k$ be the common size of a disk of primitive centers. Its threshold is integral because some primitive-input $K$-root lies on such a disk, and the thresholds agree by symmetry.

If $k>1$, each such disk contains at most $7+k-1$ of the $K$-roots over all seven inputs counted with multiplicities. Indeed there are seven residue directions for $K$-points, and the derivative of the reduced map of degree $k<7$ permits at most $k-1$ extra multiplicities in total. Every primitive input supplies at least three $K$-roots on the primitive-center disks. For $k=2$ the number is even, since in a disk with two roots counted with multiplicity one $K$-root forces the second to be over $K$ by Galois invariance. Thus $k=2$ requires at least $6+6\cdot4=30$ roots in a capacity of 24. For $k=3$ or 6 the capacity is at most 18, below $6+6\cdot3=24$.

It remains to rule out a common disk of all seven centers. Its threshold $\rho$ is again integral. Put $t=\beta_0+\pi^\rho T$ and write $(f-1)/\pi=\sum_{j=1}^7 c_j T^j$ in this coordinate. The capacity argument would give at most 13 if the derivative of the reduction were nonzero. Hence only $c_7$ is a unit. Rationality gives $7\rho\equiv1\bmod6$, and $v(c_j)\equiv j-1\bmod6$ for nonzero coefficients. If one of $c_1,\ldots,c_6$ has valuation below 6, the least such valuation is unique. Two distinct $K$-roots above $\zeta$ have the same nonzero residue in $T$ because the reduction is purely inseparable. In the divided difference between them the term with that least valuation cannot cancel. For $j<7$ the divided difference of $T^j$ is a unit, and for $j=7$ it has valuation at least 6 by the binomial expansion. Thus every lower coefficient vanishes modulo $\pi^6$. The values of $T^7$ on integral $K$-points are congruent to their residues lifted as integers modulo $\pi^6$. Above $\zeta$ and $\zeta^2$ the respective input residues for $T$ have ratio 2. This would make $2+\pi=(\zeta^2-1)/\pi$ congruent to $2$ modulo $\pi^6$, impossible.

Consequently each center has its own disk, and each disk contains one simple $K$-root for every seventh-root input, by simple lifting. The seven scaled input residues give all seven directions on that disk.

## 3. Local output labels

On each primitive-center disk $(g-1)/\pi$ is integral in its disk coordinate and has reduced degree at most $\lfloor e/6\rfloor$. Indeed the six disks are disjoint conjugates, giving that bound on the number of zeros on each. A coefficient norm larger than one would, after normalization, give seven distinct residue zeros, which is impossible. On the disk of $\beta_1$ the output exponent for input $\zeta^u$ is therefore $1+A u+B u^2+C u^3$ over $\mathbb F_7$, since the reduced input map is affine. For $d=6$ already $C=0$. Applying $\sigma_i$ gives, at $\beta_i$,
$$i+A u+B u^2/i+C u^3/i^2.$$

We next work on a larger disk containing a closest group of primitive centers. Let
$$h=\max_{i\ne j,\ i,j\ne0}v(\beta_i-\beta_j).$$
Take the disk of threshold $h$ about $\beta_1$. Its primitive centers have indices in a subgroup $H$ of $\mathbb F_7^\times$ of size $k=2,3$ or 6, since their indices are the stabilizer of the disk. Other primitive groups give $6/k$ disjoint conjugate disks. The center $\beta_0$ can belong only when $k=6$. Use as origin the mean of the primitive group, or $\beta_0$ if present in the disk. Divide by a scalar of valuation $h$, with rational unit factor chosen so that $\beta_1$ reduces to 1. This is possible because the distinct residues are permuted by multiplication by $i^h$ for $i\in H$, so none is zero. In the resulting coordinate $T$, $\beta_i$ reduces to $b_i=i^h$. The $b_i$ are all the $k$th roots of unity. Write $i=b_i^w$, where $w=1$ or $k-1$.

Set $s=-L_1(h)\ge0$, since the smaller single-center disk has strictly larger threshold. Write $F=\pi^s f$ in this coordinate. Its reduction is
$$\bar F=\delta+c(T^k-1),\quad\text{or}\quad \delta+c(T^7-T) \text{ if the extra center is inside},$$
where $c\ne0$ and $\delta$ is 1 for $s=0$ and 0 otherwise. This follows by factoring $f-1$. A polynomial proportional to a rational polynomial of degree at most 20, if integral here, has reduction of degree at most $M=\lfloor20k/6\rfloor$ by conjugacy and root counting. Even if not integral, its normalization has this degree bound.

If $C\ne0$, interpolate the seven outputs on the single-center disk of $\beta_i$ as $P_i(f)$, $\deg P_i\le6$. The coefficient of $x^j$ in $P_i(x)$ is
$$\frac17\sum_{u=0}^6\zeta^{i+(A-j)u+B u^2/i+C u^3/i^2}.$$
After expanding $(1+\pi)^r$ for each exponent represented in $0,\ldots,6$, the constant and linear sums vanish modulo 7 and the quadratic sum modulo 7 is $-C^2/(2i^4)$, independent of $j$. So $\pi^4P_i$ reduces to a nonzero multiple of $(x-1)^6$. The polynomial $\pi^{4+6s}P_i(f)$ is integral and reduces to a nonzero multiple of $(\bar F-\delta)^6$, with order exactly six at $b_i$. Its difference from $\pi^{4+6s}g$ vanishes at the seven distinct lifted points reducing to $b_i$. If the latter polynomial were nonintegral, normalizing it would give at least $7k$ zeros of its reduction. If integral, its reduction must have order exactly six at each $b_i$, since the difference is divisible by the monic product of the seven linear factors. Both alternatives exceed $M$. Thus $C=0$.

If $B\ne0$, the involution $i\mapsto B/i$ pairs indices giving equal outputs at $u=1$. At most two indices are fixed. Even with the extra center this cannot supply four distinct outputs of multiplicity one. Therefore $B=0$. With $a$ the least residue of $A$, all seven points of the disk of $\beta_i$ satisfy $g=\zeta^i f^a$ exactly. In degree six $a\le2$, since the omitted label cannot be 3 through 6.

## 4. Interpolation modulo the fourth power of the uniformizer

Put $G=\pi^{sa}g$. It is integral on the larger disk, since otherwise comparing with $\zeta^i F^a$ as above would give $7k$ residue zeros after normalization. The seven lifted points reducing to $b_i$ have monic product of linear factors congruent to $T^7-b_i\bmod\pi^4$. Indeed their product divides $F^7-\pi^{7s}$. Modulo $\pi^4$, this last polynomial equals $(\bar F-\delta)^7$ in $\mathbb F_7[\pi]/(\pi^4)[T]$. The factors $T^7-b_i$ are pairwise coprime, also coprime to the extra factor $T^7$ if present. Uniqueness of the monic coprime lift gives the claim. Explicitly, the cofactor of the product at $b_i$ is invertible modulo $T^7-b_i$ because it is so modulo $\pi$, hence the product is zero modulo this monic polynomial of the same degree.

Combining these congruences gives
$$G\equiv F^a\sum_{r=0}^3\pi^r\binom{T^{7w}}r
\pmod{\pi^4,\ T^{7k}-1}.\tag{1}$$
Indeed $T^{7w}$ equals $i$ modulo $T^7-b_i$ in this coefficient ring. Even if the extra root lies inside, only the primitive centers enter (1).

Write $W_{r,j}=[\pi^r T^j]F^a$. Without the extra center inside, $D=ka$ is the top degree at order zero. With it, $D=7a$. In both cases $D<7k$ for $0\le a\le6$ except that $D=42$ is possible with the extra center and $a=6$. In that exceptional case $\bar F^6$ has a nonzero term in degree 36, coming uniquely from five copies of $cT^7$ and one of $-cT$. It survives reduction modulo $T^{42}-1$ and exceeds 20. Otherwise (1) at order zero forces $D\le M$. This leaves $a\le3$, or $a\le2$ with the extra center inside.

At order $r$ the degree of $G$ is at most $\min(20,M+r)$. To see the $M+r$ bound, the open disk of threshold $h-1$ still has $6/k$ disjoint conjugates because distances between centers have integral valuations. There are at most $M$ roots inside it. In the coordinate $T$, every root outside this open disk contributes a linear factor normalized to have constant term 1 and linear coefficient divisible by $\pi$ in valuation. The other factors together have degree at most $M$. Multiplicativity of the coefficient norm now gives the stated bound. The same reasoning for $F$ gives the bound $k+r$ without the extra center for $k=2,3$ since $\lfloor 7k/6\rfloor=k$. For $k=6$ and the extra center outside, the reduction has degree six and the original degree is at most seven. In particular $W_{r,j}=0$ if $j>D+r$.

## 5. Finite coefficient comparisons

The entries give $(r,j)$ at which the left side of (1) vanishes while the right side has a single nonzero contribution. Use the first five rows when the extra center is outside or absent.

| $k$ | $w$ | $a=0$ | $a=1$ | $a=2$ | $a=3$ |
|---|---|---|---|---|---|
| 2 | 1 | (1,7) | (1,9) | (1,11) | (1,13) |
| 3 | 1 | (2,14) | (2,17) | (1,13) | (1,16) |
| 3 | 2 | (1,14) | (1,17) | (1,20) | (2,16) |
| 6 | 1 | (3,21) | (3,27) | (2,26) | (1,25) |
| 6 | 5 | (1,35) | (1,41) | (2,40) | (3,39) |
| 6, extra | 1 | (3,21) | (2,21) | (1,21) | — |
| 6, extra | 5 | (1,35) | (1,36) | (1,37) | — |

For $k=2,a=0$, apply the bound to $(G-1)/\pi$, integral by (1) and the degree bound at order zero. Thus degree seven is unavailable at order one. For the three entries $(k,w,a)=(3,2,3),(6,5,2),(6,5,3)$, first compare at $(1,7w)$. This forces the constant term of $\bar F^a$ to vanish, so $\bar F=cT^k$. At order $u<a$, the minimum possible degree of $F^a$ is then at least $(a-u)k$ in that coefficient. These bounds exclude the terms that wrap around modulo $T^{7k}-1$. In the last row the surviving coefficient from $\bar F^a$ has degree $a$ and value $(-c)^a$. In every other row it is the top coefficient. The multiplier is $1/r!$.

For example at $(k,w,a)=(6,5,3)$, degree 39 receives the top degree 18 from $T^{105}/6$ modulo $T^{42}-1$. The lower shifts $T^{35}$ and $T^{70}$ could only use degrees 4 and 11 at orders at most two and one, respectively. The minimum degrees there are 6 and 12. The unshifted term also vanishes. This contradicts (1) and completes the proof.

## 6. Counting candidate pairs

On any fixed algebraic curve the number of pairs $1<n\le N$, $n<m<n^3$, $n^7+1\mid m^7+1$ is $O(N^{1/8})$, with the constant allowed to depend on the curve. **If the truncated Vojta inequality holds on the surface below, the same bound holds for all pairs together.** This improves the exponent $1/6$ in the earlier project argument. It does not give a bound for the largest possible exception.

For the fixed-curve statement take an irreducible component containing infinitely many pairs and write $x=-n$, $y=-m$. Take the closure of the graph of $z=(y^7-1)/(x^7-1)$ in affine three-space. This curve contains infinitely many integral points. A component with infinitely many rational points descends to $\mathbb Q$ since distinct conjugate curves intersect in finitely many points. Siegel's theorem gives genus zero and at most two geometric punctures on the smooth projective model. The model is a projective line since it has a rational point. The punctures are the poles of $x,y,z$ taken together. A function regular off these poles has bounded denominators on the lifted integral points, also over a fixed number field. Indeed it is integral over the coordinate ring by finiteness of normalization, and a fixed integer clears the coefficients in a monic relation. Finitely many singular points can be discarded.

With one pole choose a rational parameter $t$ with this pole. Then $x=f(t)$, $y=g(t)$ and $z$ are rational-coefficient polynomials, and $t$ has bounded denominator. Unbounded inputs in the strict interval force $\deg f\le\deg g\le3\deg f$. As $z$ is polynomial the divisibility holds in $\mathbb Q[t]$. The three power maps are excluded by the signs and strict inequalities, so $d=\deg f\ge8$ by the result above. The parameter has size $O(N^{1/d})$, proving the bound.

With two poles choose a parameter $u$ over their splitting field with a zero at one and pole at the other. Both $u$ and $1/u$ have bounded denominators. Thus only finitely many fractional ideals $(u)$ occur. This gives finitely many values up to units in a field of degree at most two. The logarithmic height of $u$ is $O(\log N)$ by the height formula for the nonconstant rational map $x(u)$, so the unit theorem gives $O(\log N)$ values.

For the conditional assertion use the inequality stated as [Theorem A in the December 11 preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L266), as a hypothesis only. Blow up $\mathbb P^1\times\mathbb P^1$ at the 49 geometric points $x^7=y^7=1$. Write $E$ for the total exceptional divisor, $D$ for the two lines at infinity, and $A$ for the pullback of the sum of the two rulings. Then $K+D\sim E-A$. At an integral pair the height of $E$ is $\log\gcd(x^7-1,y^7-1)+O(1)=7\log n+O(1)$, by pulling back the ideal with these two generators. One may use this integral ideal also at 7. The archimedean contribution is bounded since the pairs stay away from the centers. The truncated counting term for $D$ vanishes outside the archimedean and bad places. For rational points and $\epsilon=1/2$ the inequality off a proper closed subset gives
$$7\log n\le \tfrac32(\log n+\log m)+O(1)\le6\log n+O(1).$$
Only bounded inputs satisfy this. The exceptional subset projects into finitely many curves and points, giving the stated conditional bound.

## Verification

Run Python 3 on the companion script. It checks the label constraints, the quadratic term of the Fourier sums, and every entry of the table with integer arithmetic modulo 7. For the Lean check use Lean 4.33.1 with the corresponding Mathlib environment. The Lean structure `Conditions` encodes the coefficient identities and the high and low degree bounds used in the table. The three printed theorems use only `propext` and `Quot.sound`. Neither file assumes the upstream conjecture.
