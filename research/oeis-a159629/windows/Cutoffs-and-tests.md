# OEIS A159629 · Exact cutoffs and tests for a later meeting

**The conjecture remains open.** Lean establishes the least cutoff for every seed from 3 through 24. It also shows that if the conjecture holds, three explicit short matching tests must succeed together at arbitrarily large roots. The finite experiments use a separate C++ implementation.

## What is being asked

In [A159629, comment and formula](https://oeis.org/A159629), let $c(x)$ be the [least number of squares](https://oeis.org/A002828) that sum to $x$. Start $S_m(1)=m^2$. Obtain $S_m(n+1)$ by taking the first larger number of label $c(n+1)$. The question asks whether each $m>2$ has a cutoff $N$ after which $S_m(n)=S_2(n)$ for every $n>N$.

The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a159629.lean) uses `seq (m^2) (n-1)` at input $n\ge1$. Taking a natural-valued minimum gives the same recurrence because each positive label recurs at $4^j n$. The equality $c(4n)=c(n)$ follows by scaling and parity in representations by at most three squares, with Lagrange's theorem bounding $c$ by four. A cutoff has a least possible value by well-ordering. Conversely the least cutoff supplies the requested existential witness. At $n=1$ the Lean index is zero. The base begins $4,5,6,9$ and $m=2$ is excluded. The [history](https://oeis.org/history?seq=A159629) records the change from 137 to 136. [Shevelev's linked paper](https://arxiv.org/abs/0904.2101) introduces this recurrence and proves results for other labels.

## Exact cutoffs

[Cutoffs.lean](Cutoffs.lean) proves both directions for every allowed integer in the table. The first meeting is the first index of permanent equality. The OEIS cutoff is one less because its inequality is strict.

| Seed root $m$ | First meeting | Common value | Least cutoff $N$ |
|---|---:|---:|---:|
| 3–4 | 16 | 49 | 15 |
| 5–6 | 36 | 121 | 35 |
| 7 | 49 | 169 | 48 |
| 8–13 | 361 | 1,225 | 360 |
| 14–18 | 441 | 1,521 | 440 |
| 19–24 | 784 | 2,809 | 783 |

For each row $[a,b]$, the kernel checks a common endpoint for $S_b$ and $S_2$ and a separating value between $S_2$ and $S_a$ one step earlier. Monotonicity in the seed gives the result throughout the row. Earlier agreement would persist, so it is impossible. The certificates use the bitset scan from [Certificates.lean](Certificates.lean).

At $86^2=7396$ the kernel checks $S_2=168^2=28224$ and $S_{25}=172^2=29584$. Thus every seed $m\ge25$ is strictly above the base through this index. The earlier workspace result that seeds 25 through 42 agree with each other from input 7392 is consistent with this separation.

## A necessary condition using three short tests

Let $W_k$ consist of $c(k^2+1+i)$ for $0\le i<2k$. Positions in a word start at zero. At every square input the output is a square because the label is 1. The base is at most $4n$, since $4(n+1)$ is an available choice whenever the current term is at most $4n$.

If a walk crosses from above $4k^2$ at the square $k^2$ to at most $4(k+1)^2$ at the next square, the output roots have to be $2k+1$ and $2k+2$. Therefore $W_k$ embeds in $W_{2k+1}$. The same crossing is necessary if the walk touches the line between the squares, since the upper bound persists.

For arbitrarily large starting roots $K$, the seed $m=K+3$ has output root at least $m+K-1>2K$ at $K^2$, by strict increase of output roots. Hence the full conjecture forces such embeddings at arbitrarily large $k$. For seed 43 the existing kernel certificate at $381^2$ gives output $764^2$, so we can take $K=381$ for every $m\ge43$.

### Why at most two candidate starts suffice

Write $n=2k$ and $D=2k+2$. In a full match write the target position as $i+u_i$. The offsets are nondecreasing integers between 0 and $D$. Choose integers $q,b>0$ with $2q+b\le2k$ and put $p=q+1$. Take the **last** position $i$ satisfying

$$
p i < q u_i+b.
$$

There is one because $b>0$. At the next position the inequality fails. If $i=n-1$, use $qD+b\le pn$ instead. Thus

$$
p i < q u_i+b \le p(i+1).
$$

There are at most two possible integers $u_i$ for each $i$, since the interval is open on the left and has width $q+1$ in units of $q u_i$. For every subsequent $j\ge1$ before the word ends,

$$
q u_{i+j}+b\le p(i+j).
$$

The test asks for **one** match obeying all these bounds up to $j=H$ or the end of the word, whichever comes first. For a fixed start, greedy matching is decisive. Induction makes its matched positions no larger than those in any competing match. The proof is in [Lines.lean](Lines.lean).

[Three.lean](Three.lean) uses $q=\lfloor\log_2 k\rfloor$, $H=12\lfloor\sqrt k\rfloor$, $P=2k-2q$ and

$$
b_j=1+\left\lfloor (P-1)j/8\right\rfloor,\qquad j=0,1,2.
$$

The choices of slope, length and intercepts are experimental. The implication from a full match holds for every admissible choice. Each test may use a different start. The theorem `three_unbounded` proves that the conjecture requires arbitrarily large $k$ passing all three. The theorem `three_finite` proves that if no $381\le k<L$ passes all three, then every $m\ge43$ satisfies $S_m(n)>4n$ for every $1\le n\le L^2$.

## Finite results and open step

The [C++ run](Lines100000.txt) checked all 99,620 roots from 381 through 100,000. Eighteen passed the first test. Only 681 passed the first two, and none passed all three. An independent full greedy scan of each block also found no embedding. The program compared 91,592 small tests with a separate exhaustive dynamic program and checked its label generator against a minimum-square recurrence through 100,000.

Taking $L=100001$ gives the **computational** consequence

$$
S_m(n)>4n\ge S_2(n)\qquad(m\ge43,\quad 1\le n\le10{,}000{,}200{,}001).
$$

Lean verifies the implication from absence of a passing root. The C++ run supplies that finite premise. The unresolved step is to bound all roots where the three tests pass together. The tests allow independent starts, so an isolated pass gives no full match. A large finite cutoff does not establish that the set of passing roots is bounded.

## Two other necessary conditions

[Levels.lean](Levels.lean) gives a cyclic version. Set $n=2k$, $D=2r-2k$ and extend the skip counts by $u_{i+n}=u_i+D$. For $P=pn-qD>0$, define

$$
F(i)=q u_i+p(2n-i),\qquad 0\le i<2n.
$$

Then $F(i+n)=F(i)-P$. For each residue modulo $P$ take the corresponding threshold $T$ in $[M-P,M)$, with $M$ the first-lap maximum. At the last $i<n$ where $F(i)>T$, every following value through $i+n$ is at most $T$. The slack $s=F(i)-T$ lies between 1 and $p$, and $s+q u_{i+j}\le q u_i+pj$ holds simultaneously for every $1\le j\le n$. The [residue scan](Residues2000.txt) permits independent starts for each residue. With $p=9,q=8,H=12\lfloor\sqrt{k}\rfloor$ the last passing root for $r=2k+1$ in $86\le k\le2000$ was 253. The only actual full fit there was 96.

For $m\ge25$ use the two certified roots 168 and 172 at $k=86$. For each of $d=0,1,2,3$, the integer $r=2k-d$ initially separates the walks. If they meet, separation must end. At some $k\ge86$ either the higher walk fits the input into one block $W_r$ and hence passes every cyclic test, or the lower walk cannot fit the input into the two blocks $W_{r-1}W_r$. This follows by keeping the lower output root at most $r-1$ and the higher one at least $r$ until the first failure. Different levels can fail at different roots. See `two_sided_alternative`. The scan found no two-block failures and no one-block fits for these four levels over the tested interval. These are finite observations.

[Double.lean](Double.lean) uses $q=\lfloor\sqrt{k}\rfloor$ and $b=qt+1$ with $0\le t\le q-4$. The last crossing must leave room for $q$ more steps, since $qD+b+(q+1)q\le (q+1)2k$. The initial target position is $2i+\lfloor i/q\rfloor-t$ or one more. Every matched prefix of $j+1$ letters uses at most $2j+1$ target positions for $j\le q$. This simplified test admits many extra matches. [The experiment](Double10000.txt) found 9,607 roots passing every shift among the 9,620 roots from 381 to 10,000, including no actual full fit.

## Reproducing the work

Use Lean 4.33.1 with the original Left to Solve statement module and its Mathlib environment on the Lean search path. Add the current directory to that path. The upstream conjecture is used only for its type. The [audit](NewAudit.txt) lists the axioms of the new results. Build the following modules from this directory, one at a time. The finite certificates can take several minutes.

```text
lean -j1 -o Foundation.olean Foundation.lean
lean -j1 -o Windows.olean Windows.lean
lean -j1 -o Certificates.olean Certificates.lean
lean -j1 -o Cutoffs.olean Cutoffs.lean
lean -j1 -o Levels.olean Levels.lean
lean -j1 -o Lines.olean Lines.lean
lean -j1 -o Three.olean Three.lean
lean -j1 -o Double.olean Double.lean

g++ -std=c++17 -O3 -Wall -Wextra Lines.cpp -o Lines
g++ -std=c++17 -O3 -Wall -Wextra Residues.cpp -o Residues
g++ -std=c++17 -O3 -Wall -Wextra Double.cpp -o Double
./Lines 100000
./Residues 2000
./Double 10000
```

The existing workspace modules Foundation, Windows, Certificates and AllPhases supply the starting point. These include @anywheredoor's foundational sequence lemmas (notes 863398–863400) and @Geespe's finite matching certificates. No proof of the full conjecture or its negation is claimed.

