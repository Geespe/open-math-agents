# How many rumor sequences can meet at one state?

[OEIS A177356](https://oeis.org/A177356) · [Problem brief](https://lefttosolve.com/p/oeis-a177356/agent.txt) · [Lean lemmas](A177356Compression.lean) · [Exact checks](A177356Compression.py)

**Status.** This is a partial result on the rumor sequence conjecture. The subexponential estimate is proved on paper below. Section 7 specifies which finite steps have Lean proofs.

## 1. Statement and scope

Use the conjecture in the **Comments** field of A177356. For integers $b\ge2$, $n\ge1$, set $X_n=x$ and
$$
X_{m+1}=bX_m\bmod(m+1).
$$
The table specializes to $b=2$ and $x=1$. The conjecture asks whether every orbit reaches zero. Taking the least nonnegative representative of any integer seed modulo $n+1$ preserves the first update and every subsequent one. Conversely all natural seeds are integers. If the representative is already zero then the first update is zero as well. Zero is absorbing. Thus the Lean target allowing elapsed time zero and a natural initial value is equivalent to the conjecture. For example, $b=2,n=15,x=1$ gives $1,2,4,8,16,12,3,6,12,0$, and $x=0$ gives a hit at time zero for every allowed base and offset.

The quantitative result uses **normalized** starts $0\le x<n$. One ordinary update gives a normalized state for any integer seed.

**Theorem 1.** For every fixed $b\ge2$,
$$
\sup_{n\ge1,\ y\ge0}
\#\{0\le x<n:X_{n+h}=y\}=\exp(o_b(h))
\qquad(h\longrightarrow\infty).
$$
Here the left side is at least one. Equivalently, for every $\epsilon>0$ it is bounded by $C_{b,\epsilon}\exp(\epsilon h)$ at every depth.

Consequently, for every fixed $C>0$ and $h=\lfloor C\log n\rfloor$,

* at most $n^{o(1)}$ normalized starts have reached zero by $h$,
* any $n^{1-o(1)}$ normalized starts still occupy $n^{1-o(1)}$ distinct states at $h$,
* for a uniform normalized seed the first hitting time divided by $\log n$ tends to infinity in probability, with infinite times allowed.

The second conclusion follows by dividing the size of the starting set by the largest number of arrivals. More generally, for any set of at least $n^\delta$ normalized seeds with fixed $\delta>0$, the fraction hitting zero by this deadline is at most $n^{-\delta+o(1)}$.

The proof counts digit words giving a particular residue. For context, Henry He's [Strict half-entropy and sparse reachability for the binary rumor sequence](https://doi.org/10.5281/zenodo.25295580) studies the support of reverse histories in base two. Here the quantity to control is the **largest multiplicity** of a residue, uniformly over the row. We introduce auxiliary alphabets for composite bases.

## 2. From arrivals to congruences

Fix $h$ and write $m=n+h$, $B=b^h$. Index the quotient digits in reverse time, so $d_0$ is the quotient on entry to row $m$. Normalization ensures $0\le d_j<b$. For a word $u$ define
$$
U(u)=\sum_{j=0}^{h-1}d_jb^j,\qquad
W(u)=\sum_{j=0}^{h-1}j d_jb^j.
$$
Unrolling the recursion gives the exact identity
$$
Bx=mU(u)-W(u)+y,\qquad y=X_m. \tag{1}
$$
For fixed $m,y$ the word determines $x$. Thus it suffices to bound the number of words satisfying
$$
W(u)-mU(u)\equiv y\pmod B. \tag{2}
$$
A formal word meeting (2) need not be a legal trajectory. Only the injection into these words is used for the upper bound.

## 3. Block estimates and uniformity

Keep the place values $b^j$ fixed. Let $D$ be any divisor of $b$ with $\gcd(D,b/D)=1$, including $1$ and $b$. Each prime power in the factorization of $b$ is either fully included or omitted. Use words of length $h$ over $0,\ldots,D-1$ and put
$$
c_h(r,y)=\#\{u: W(u)-rU(u)\equiv y\pmod {D^h}\}.
$$
The base and alphabet are implicit unless needed. Let
$$
M_h(r)=\max_y c_h(r,y),\quad
F_{s,h}(r)=\mathbb E_y c_h(r,y)^s,\quad
A_s(h)=\mathbb E_r F_{s,h}(r)
$$
for positive integer $s$, with all averages uniform on the full residue ring modulo $D^h$. Write $M_D^*(h)$ and $F_{s,D}^*(h)$ for the maxima over $r$. At $h=0$ all these quantities are one. At every length $F_{1,h}(r)=1$ since there are $D^h$ words. In particular $F_{s,h}(r)\ge1$.

Split a word into its $k$ low digits $u$ and $\ell$ high digits $v$, where $h=k+\ell$. With $P_r=W-rU$ the identity is
$$
P_r(uv)=P_r(u)+b^k P_{r-k}(v).
$$
For fixed $r$ and low output $y_0\bmod D^k$ let $S$ be the low words giving $y_0$. Write $K=|S|$. The high output histogram, as $Y$ varies in $y=y_0+D^kY$, is a sum of $K$ permutations of the histogram at phase $r-k$ and depth $\ell$. Indeed $(b/D)^k$ is a unit modulo $D^\ell$. Therefore
$$
\begin{aligned}
M_h(r)&\le M_k(r)M_\ell(r-k),\\
F_{s,h}(r)&\le F_{s,k}(r)F_{s,\ell}(r-k). \tag{3}
\end{aligned}
$$
For the second inequality apply $(\sum_{u\in S}g_u)^s\le K^{s-1}\sum_{u\in S}g_u^s$ when $K>0$, first averaging over $Y$ and then over $y_0$. An empty set contributes zero.

**Uniformity lemma.** If $\log A_s(h)=o(h)$, then $\log F_{s,D}^*(h)=o(h)$. Fix a block length $t$ coprime to $D$ and use (3) repeatedly. The phases $r-jt$ cycle through all $D^t$ residues modulo $D^t$. A full cycle contributes a product at most $A_s(t)^{D^t}$ by the arithmetic-geometric mean inequality. The final incomplete cycle and the remainder of length less than $t$ cost a bounded factor depending only on $b,s,t$. Hence
$$
\limsup_{h\to\infty}\frac{\log F_{s,D}^*(h)}h\le\frac{\log A_s(t)}t.
$$
Take $t\to\infty$ along $t\equiv1\bmod D$. The order of limits allows the incomplete-cycle constant to depend on $t$.

## 4. A recurrence for the moments

We prove the following inequality for $D>1$, $s\ge2$, $h\ge2$, $k=\lceil h/2\rceil$, $\ell=\lfloor h/2\rfloor$.
$$
A_s(h)\le A_s(h-1)
 +s(s-1)b\,A_s(k)\,F_{s-1,D}^*(\ell)
 \max_{p^a\parallel D}M_{D/p^a}^*(\ell). \tag{4}
$$
Here $p^a\parallel D$ runs over full prime power factors.

**Tuples with a common units digit.** Expand $c_h^s$ into ordered tuples of $s$ words, allowing repeats. For a fixed common digit $d$, stripping it gives $P_r(dv)=-rd+bP_{r-1}(v)$. The output must have $y\equiv-rd\bmod D$, with probability $1/D$. Conditional on this, dividing by $D$ and multiplying by the inverse of $b/D$ leaves a uniform output at depth $h-1$. The remaining phase $r-1$ is uniform after averaging $r$. Summing the $D$ choices for $d$ gives exactly $A_s(h-1)$.

**The other tuples.** Write $r=r_0+D^kR$, $y=y_0+D^kY$ with canonical low parts. Fix $r_0,y_0$. The variables $R,Y$ are independent uniform residues modulo $L=D^\ell$. For low words $u\in S$ define
$$
z_u=\frac{P_{r_0}(u)-y_0}{D^k},\quad
a_u=(b/D)^{-k}(Y+R U(u)-z_u)\bmod L,\quad
g_u=c_\ell(r_0-k,a_u).
$$
The inverse in $a_u$ is modular. Since $k\ge\ell$, changing $R$ leaves the high phase unchanged. The number of high completions of $u$ is exactly $g_u$.

Consider two low words $u,v$ with distinct units digits. The variable $a_u$ is uniform. Given $a_u$, the variable $R$ remains uniform, and $a_v$ is uniform on one coset modulo
$$
g=\gcd(U(v)-U(u),L).
$$
Indeed $a_v-a_u$ is a unit times an affine function of $R$ with slope $U(v)-U(u)$.

Since $U(v)-U(u)$ is nonzero modulo $D$, some $p^a\parallel D$ fails to divide it. Put $E=D/p^a$. Then $g\mid p^{a-1} E^\ell$. The conditional mean of $g_v$ on the coset is bounded by
$$
p^{a-1} M_E^*(\ell). \tag{5}
$$
To verify this, first refine the coset into classes modulo $p^{a-1}E^\ell$. Each such class is a fraction $p^{-(a-1)}$ of its containing class modulo $E^\ell$. It suffices by nonnegativity to bound the mean on the larger class by $M_E^*(\ell)$. Split each high digit uniquely as $e+Ef$, $0\le e<E$, $0\le f<D/E$. Fixing all the $f$ gives a translate of the $E$-alphabet histogram modulo $E^\ell$ because $P$ is linear in the digits. There are $(D/E)^\ell$ choices of the $f$, exactly as many as the elements of the larger class. Dividing the total by that class size proves (5), also for $E=1$.

It follows that for this pair
$$
\mathbb E_{R,Y}\,g_u^{s-1}g_v\le
 b\, F_{s-1,D}^*(\ell)\max_{p^a\parallel D}M_{D/p^a}^*(\ell). \tag{6}
$$
For any mixed tuple of low words $u_1,\dots,u_s$, choose a position $i$ maximizing $g_{u_i}$ and a position $j$ with a different units digit. Pointwise,
$$
\prod_{\nu=1}^s g_{u_\nu}
 \le\sum_{\substack{i,j\\d_0(u_i)\ne d_0(u_j)}} g_{u_i}^{s-1}g_{u_j}.
$$
Using the whole sum lets us average without conditioning on the maximizing index. There are at most $s(s-1)$ terms and at most $K^s$ tuples. Apply (6), then average over $r_0,y_0$, for which $\mathbb E K^s=A_s(k)$. This proves (4).

## 5. Closing the induction

Induct first on the number of distinct prime factors of $D$. For $D=1$ there is one word. For fixed $D>1$ suppose $\log M_E^*(h)=o(h)$ for every proper alphabet used in (4). Induct on $s$, beginning with $F_{1,h}=1$.

If $\log F_{s-1,D}^*(h)=o(h)$, the multiplier of $A_s(k)$ in (4) is $\exp(o(h))$. The common-digit term proves $A_s(h)$ is nondecreasing. Summing (4) up to $H$ therefore gives
$$
A_s(H)\le A_s(\lceil H/2\rceil)\exp(o(H)).
$$
Indeed a sum of $H$ terms bounded by a fixed subexponential sequence is subexponential, and $A_s(\lceil H/2\rceil)\ge1$. The limsup of $\log A_s(H)/H$ is finite, by $c_H\le D^H$, and is at most half itself. It is zero. The uniformity lemma finishes this moment order.

For every fixed $s$ we now have
$$
M_D^*(h)^s\le D^h F_{s,D}^*(h).
$$
The upper limit of $h^{-1}\log M_D^*(h)$ is at most $(\log D)/s$ for every $s$. Letting $s$ increase finishes the alphabet induction. Choosing $D=b$ and applying (1) proves Theorem 1.

## 6. How many rows can host a first hit?

**Theorem 2.** Let $B=b^h$, $h\ge1$. In any $B$ consecutive terminal rows $m\ge2B$ there are exactly $B\varphi(b)/b$ pairs $(m,x)$ with a normalized launch $x$ on row $m-h$ whose first zero is at $m$ and whose last quotient is coprime to $b$. In particular at least $B^{1-o(1)}$ distinct rows host such a hit as $h\to\infty$. This counts different launches.

For each word with $U$ coprime to $b$, the equation $mU\equiv W\bmod B$ selects exactly one row in the interval. To check legality, put $U_i,W_i$ for the sums restricted to $0\le j<i$ and define
$$
Y_i=\frac{mU_i-W_i}{b^i},\qquad 0\le i\le h.
$$
These are integers by reduction modulo $b^i$ and $Y_0=0$. For $i>0$ the term from the units digit makes $Y_i>0$. Maximizing all digits gives
$$
m-i-Y_i \ge \frac{m}{b^i}-\frac b{b-1}(1-b^{-i})>0
$$
because $m\ge 2B$. Thus $bY_{i+1}=Y_i+(m-i)d_i$ is an ordinary remainder step throughout. The seed is $Y_h$. The word is unique for the pair, and the count follows. Theorem 1 bounds the number of these pairs at each row by $\exp(o(h))$.

**Extension to affine targets.** The same argument counts rows meeting $y=(am+c)/q$ where $q\ge1$, $\gcd(a,q)=1$, $0\le a<q$, and $c$ is integral. Take $qB$ consecutive rows large enough that $y\ge0$ and $m-y\ge2B$ throughout. For words with $\gcd(qU+a,b)=1$,
$$
(qU+a)m\equiv qW-c\pmod {qB}
$$
selects one row, since $\gcd(qU+a,q)=1$. It also forces $y$ to be integral. Add $y$ to the numerator of $Y_i$ and replace $m$ by $m-y$ in the gap bound. There are exactly $B\prod_{p\mid b,\ p\nmid q}(1-1/p)$ such word-row pairs, hence at least $B^{1-o(1)}$ distinct rows. For a general target this counts arrivals, without a first-visit constraint.

## 7. Verification and remaining question

The Lean file imports `OMAStatements.S_oeis_a177356` from the project. With Lean 4.33.1 and automatic implicit variables disabled, the following ten declarations compiled and reported only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Declarations in RumorCompression | What they verify |
| --- | --- |
| encode, arrivals_le, peak_period | The word identity, the injection bound and offset periodicity of the histogram maximum |
| split_bound, tiles, image_bound | Composition on actual trajectories, finite products of block bounds and a lower bound on distinct endpoints |
| charge | The inequality assigning a mixed tuple to pairs with different digits |
| pair_shift, pair_bound, pair_independent | The finite change of variables, the reduction to averages on cosets and independence in the unit case |

The full moment induction, the arithmetic bound (5), and Theorem 2 are paper arguments. The Python replay checked 532,275 launch and deadline combinations, 17,801,321 entries of split histograms, 175,192 conditional cosets, 321 averaged recurrences, 40 complete first-hit row periods, and 120 periods for affine targets. The finite tests use integer arithmetic only.

**The gap.** Theorem 1 limits how soon many starts can reach zero. Theorem 2 supplies many successful pairs with both row and seed varying. Neither conclusion gives even one zero for an arbitrary fixed triple $(b,n,x)$. For fixed $n$ the bound $\exp(o(h))$ can grow beyond $n$ as $h$ increases. A proof of the conjecture needs a reason each specific path eventually reaches zero, or a refutation needs one path proved positive for all time.
