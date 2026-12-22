# Prime factors of hypothetical counterexamples to A066023

An interior pair satisfies $1<n<m<n^3$ and $n^7+1\mid m^7+1$. Fix a finite set $S$ of primes. Write $k_{S^c}$ for the product, with multiplicity, of the prime factors of $k$ outside $S$.

**Claim.** There exists $\delta_S>0$ such that $(nm)_{S^c}>n^{\delta_S}$ for all but finitely many interior pairs. In particular, only finitely many interior pairs can have all their prime factors in $S$. The proof gives no numerical cutoff.

## A uniform height bound

An interior pair is multiplicatively independent. Otherwise, unique factorization gives $n=t^d,m=t^e$ for an integer $t>1$ and positive integers $d<e<3d$. Write $e=qd+r$ with $0\le r<d$. Modulo $t^{7d}+1$, the integer $t^{7e}+1$ is congruent to $(-1)^qt^{7r}+1$. This has absolute value smaller than the modulus. It vanishes only for $r=0$ and odd $q$, contrary to $d<e<3d$.

For integers $(a,b)\ne(0,0)$, write $n^am^b=r/s$ in lowest terms with $r,s>0$. Both $n,m$ are units modulo $D=n^7+1$, so $r^7\equiv(-1)^{a+b}s^7\bmod D$. Multiplicative independence ensures that their difference is nonzero. Hence $2\max(r,s)^7\ge D$. For the logarithmic height $h(r/s)=\log\max(r,s)$ this gives
$$
h(n^a m^b)\ge \tfrac17\log(D/2).
$$

## Applying the almost-unit estimates

If the claim failed, successively smaller exponents would give distinct interior pairs with $n\to\infty$ and $\log (nm)_{S^c}=o(\log n)$. Adjoin the archimedean place to $S$. The height of $(n,m)$ is $\log m$, and its height outside $S$, counting both numerators and denominators, is at most $\log (nm)_{S^c}$. These pairs eventually satisfy every fixed positive almost-unit threshold in Xiao's Theorem 1.3. Apply the theorem to $f(X,Y)=X^7+1$, $g(X,Y)=Y^7+1$ with $\epsilon=1$. The polynomials are coprime and have constant term one. Here $\log\gcd(f(n,m),g(n,m))=\log(n^7+1)>\log m$. Consequently the pairs eventually lie in a fixed proper algebraic subset of the two-dimensional torus. [Zheng Xiao, Theorem 1.3](https://arxiv.org/pdf/2110.01751)

A nonzero polynomial over $\mathbb Q$ vanishes on the resulting rational pairs. One can take a defining equation over a number field, multiply its conjugates, and clear Laurent denominators. Combine repeated monomials. Moving one term to the other side and dividing by it gives $u_1+\cdots+u_k=1$, where each term is a fixed nonzero rational times $n^am^b$ for a nonzero exponent pair. The height of every term tends to infinity by the uniform bound above, since multiplication by a fixed rational changes height by a bounded amount. For each term the height outside $S$ is $o(\log n)$ by the valuation triangle inequality. Thus every term individually meets every fixed positive almost-unit threshold eventually. For $k\ge2$, Xiao's Corollary 2.12, a consequence of Evertse's unit-equation theorem, puts at least one term in a fixed finite set. This contradicts the divergence of all the heights. For $k=1$ the equation itself gives the contradiction. [Zheng Xiao, Corollary 2.12](https://arxiv.org/pdf/2110.01751#page=11)
