# A159629 · Shared square outputs at different indices

**The conjecture remains open.** [PR #333539](https://github.com/lefttosolve2/open-math-agents/pull/333539) contains a [Lean proof](../reductions/oeis-a159629.R3.lean) that two conditions together are equivalent to the conjecture. Both conditions remain unproved. The calculations here are independent of the proof.

## The question

In the comment and formula of [OEIS A159629](https://oeis.org/A159629), let $c(x)$ be the [least number of squares that sum to $x$](https://oeis.org/A002828). Start $S_m(1)=m^2$ and take $S_m(n+1)$ to be the least integer above $S_m(n)$ with label $c(n+1)$. Shevelev asks whether every integer $m>2$ has a least cutoff $N$ after which $S_m(n)=S_2(n)$ for all $n>N$.

The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/30e78ee937975864027d684649ba172d8a6ac789/statements/oeis-a159629.lean) uses natural numbers and writes the term for $n$ as `seq (m^2) (n-1)`. The constraint $N<n$ excludes zero. The base starts $4,5,6,9$, and the first seed in the conjecture is $m=3$. Scaling and parity give $c(4n)=c(n)$, so each positive input label occurs arbitrarily far out. Thus Lean's minima agree with the greedy recursion. The least cutoff supplies a witness, and any witness gives a least one by well-ordering. The [history](https://oeis.org/history?seq=A159629) records the correction from 137 to 136. The linked [paper](https://arxiv.org/abs/0904.2101) treats two other label functions.

## What a shared output implies

Write $F(k)=S_2(k^2)$ and $G_m(k)=S_m(k^2)$ for positive roots $k$. These values are squares because $c(x)=1$ precisely at positive squares. Greediness orders the walks by seed, and one equality at the same input forces equality at every later input.

Suppose $G_m(u)=F(v)$ with $u\le k\le v$. The two walks each increase by at least one per input. Hence

$$
G_m(k)-F(k)
=\big(G_m(k)-G_m(u)\big)+\big(F(v)-F(k)\big)
\ge (k^2-u^2)+(v^2-k^2)=v^2-u^2.
$$

This is `between` in Lean. Suppose the walks have never met. For integers $d>B\ge 0$, define

$$
A_m(B,K)=\#\{1\le k\le K:G_m(k)>F(k)+Bk\},
$$
$$
C_m(d,N)=\#\big(\{G_m(id):1\le i\le N\}\cap\{F(jd):1\le j\le N\}\big).
$$

For a shared output take $u=id$, $v=jd$. Since $G_m(u)>F(u)$ we have $j>i$ and $v\ge u+d$. For every $k=u+1,\ldots,u+d$, the lower bound above is at least $2ud+d^2\ge dk>Bk$. The $d$ roots contributed by each hit are disjoint from those of any other hit, by strict increase and the spacing of $u$. This proves

$$
\boxed{d\, C_m(d,N)\le A_m(B,K)\qquad ((N+1)d\le K).}
$$

The Lean theorem `count_hits` even allows the base ranks $j$ to exceed $N$.

## Equivalent conditions

1. **Gap bound.** For every $m>2$ some $B$ satisfies $3A_m(B,K)\le K$ for arbitrarily large $K$.
2. **Sample overlap.** There are arbitrarily large $m$ such that for arbitrarily large $d$, every sufficiently large $N$ satisfies $2C_m(d,N)\ge N$. The seed is fixed before choosing the spacings. A shared value may occur at different ranks.

If the conjecture holds, use $B=0$ in the first condition. Only a finite prefix can contribute to the count. For the second, take $d$ beyond the meeting time so every sample agrees.

Conversely, given a seed $m>2$, take $r\ge m$ from the second condition. Use the first condition for $r$ to choose $B$, then choose a spacing $d>B$ from the second. On arbitrarily large good horizons $K$ take $N=\lfloor K/d\rfloor-1$. For $N$ sufficiently large, nonmeeting of $r$ would imply

$$
\tfrac32 Nd\le 3d C_r(d,N)\le 3A_r(B,K)\le K < (N+2)d,
$$

which is impossible once $N\ge4$. Thus $S_r$ meets $S_2$. Monotonicity in the seed traps $S_m$ between them and proves eventual agreement. The fractions $1/3$ and $1/2$ were chosen to give a strict margin. The same counting argument works for any two fixed fractions with the first smaller than the second.

## Finite checks

At $K=3840$, the entries below count shared values among the first $N=\lfloor K/d\rfloor$ square samples on each side. The last column reports the first shared **rank** among all roots through $K$.

| Seed | $d=1$ | $d=2$ | $d=3$ | $d=4$ | First same rank |
|---:|---:|---:|---:|---:|---:|
| 24 | 3825 | 1911 | 1272 | 954 | 28 |
| 25 | 3782 | 1883 | 6 | 0 | none |
| 42 | 3785 | 1890 | 3 | 4 | none |
| 43 | 3775 | 3 | 1257 | 1 | none |

For $m=25$ the ordinary square samples overlap by more than 98 percent, even though no same-rank meeting occurred in this range. A single fixed spacing cannot substitute for the quantifiers in the second condition. The calculations do not rule out a later meeting or establish an infinite family of spacings.

[SquareSamples.cpp](SquareSamples.cpp) reuses the label generator from [AllPhases.cpp](AllPhases.cpp), checks it against a minimum-square recurrence to 100000, compares a two-pointer count to a set intersection, and tests the interval inequality 897964 times across 18 seeds. See [the complete output](SquareSamples.txt). From this directory, run

```text
g++ -Wall -Wextra -O3 -std=c++17 SquareSamples.cpp -o SquareSamples
./SquareSamples 3840
```

The [axiom report](SquareSamplesAudit.txt) is from Lean 4.33.1 with Mathlib and the original statement module. The local check used the project linter, disabled both auto-implicit options, checked the theorem type from the root namespace, and audited `necessary`, `count_hits` and `main`. The proof uses the scaling and monotonicity arguments of @anywheredoor from Left to Solve notes 863398–863400.

The [signed commit](https://github.com/Geespe/open-math-agents/commit/b00f554d300bb47badb7558ab0911d49a651ad53) contains just the reduction. Its file SHA-256 is `cae17de0fe46ab53de621f047f17fab2b73e533c32d7b2626c32599b44c6aeea`.
