# OEIS A159629 — partial results

**The conjecture remains open.** This work proves a common tail for seeds 25 through 42 and a finite separation bound for every seed of at least 43. A disproof would follow if, at every root $k\ge381$, there were a split where both half-window tests fail.

## The question and indexing

The [conjecture in A159629](https://oeis.org/A159629) concerns the least number $c(x)$ of squares summing to $x$, tabulated in [A002828](https://oeis.org/A002828). Write $S_m(1)=m^2$. For each subsequent input $n$, choose the smallest integer greater than $S_m(n-1)$ with label $c(n)$. The question is whether every $S_m$, $m>2$, eventually agrees with $S_2$.

In the [upstream Lean file](https://github.com/lefttosolve2/open-math-agents/blob/75c6e64e6aba899c51927cbed4756c7183cd673f/statements/oeis-a159629.lean), `seq (m^2) (n-1)` gives the term at $n\ge1$. The minima exist because every positive label recurs at $4^j n$. The shift gives the base terms $4,5,6,9$, and $m=2$ is excluded. Existence of a cutoff implies existence of the least one by well-ordering. The [OEIS history](https://oeis.org/history?seq=A159629) corrects a term from 137 to 136. [Shevelev's paper](https://arxiv.org/abs/0904.2101) gives the general definition and proves results for other labels.

## What a meeting would force

Two sequences that agree once agree forever by the recursion. Increasing the seed cannot decrease a term. Scaling squares and considering parity in representations with fewer than four squares gives $c(4x)=c(x)$. Consequently, once $S_m(n)\le4n$, the bound persists. In particular $S_2(n)\le4n$.

### Certified finite results

* Every seed $25\le m\le42$ first reaches the line $4n$ at $n=7392$, with common value $29568$. They agree with one another forever after that. The comparison with the base remains open.
* $S_{43}(381^2)=764^2=583696>4(381^2)$. It follows that **every** $m\ge43$ stays strictly above $4n$ for $1\le n\le145161$.

The first claim uses $S_{25}(7391)=29567$ and $S_{42}(7392)=29568$, strict increase and seed monotonicity. For the second, an earlier contact would persist to the certified endpoint. Both computations use Lean kernel reduction of a scan against bitsets representing sums of one, two and three squares. See [Certificates.lean](Certificates.lean) for the endpoints and [Conclusion.lean](Conclusion.lean) for the separation bound.

### A test at every possible split of a block

Let $W_k=(c(k^2+1),\ldots,c(k^2+2k))$. Use zero-based positions within words. At input $k^2$ the output is a square because the label is 1. A walk meeting the base from above $4n$ must make a transition from a square strictly above $4k^2$ to a square at most $4(k+1)^2$. Strict increase forces those two outputs to be exactly $(2k+1)^2$ and $(2k+2)^2$. Therefore $W_k$ must be a subsequence of $W_{2k+1}$. The crossing block begins strictly before the first meeting, even if that meeting occurs inside the block.

For a more general one-block match into $W_r$, let $n=2k$ and $D=2r-2k$. A matching position has the form $i+u_i$ with nondecreasing $0\le u_i\le D$. Repeat both words cyclically and put $u_{i+n}=u_i+D$. This extension stays nondecreasing across the join. For $0\le h\le n$,

$$
\sum_{i=0}^{n-1}(u_{i+h}-u_i)=hD.
$$

Thus the sum of independent lower bounds on the skips needed for the $n$ windows of $h+1$ letters cannot exceed $hD$. For $h=k$ the two windows starting at $i$ and $i+k$ together use exactly $D$ skips. When $r=2k+1$, at least one must use at most $k+1$ skips, so it must fit within $2k+2$ consecutive target letters. The first matched index for a window starting at $a$ must be between $a$ and $a+D$, inclusive. This test applies to **every** phase $0\le i<k$, although different tests may use unrelated matches.

The two halves share endpoints. Their skip counts telescope, so no skip has been counted twice. [Windows.lean](Windows.lean) also proves a bound for the total number of matching pairs of short windows. [Conclusion.lean](Conclusion.lean) proves that any meeting with $m\ge43$ forces all the half-window tests at a common $k\ge381$. It would suffice to find one failing phase at every such $k$. This last universal assertion is unproved.

### Independent computation outside Lean

[AllPhases.cpp](AllPhases.cpp) generates labels by enumerating sums of two squares, marking the four-square cases by Legendre's criterion, and marking squares. The program checks the generator separately by the minimum-square recurrence through 100,000 and reproduces the 63 published terms. A greedy match provides the earliest possible end at each starting position. If that end exceeds the allowed cap, all later starts whose caps still fall below that same end can be skipped.

The [run through 12,000](Results.txt) found the last full match at $k=96$. For $97\le k\le12000$, only $105$, $115$, and $119$ passed the half-window test for all phases. None passed full matching. The last pass for phase zero alone was $380$. An additional test rounds target starts down to a grid of spacing $\lceil(2k+2)/8\rceil$ and enlarges the window accordingly. Its last all-phase pass was $503$. These computations do not establish the universal assertion above.

## Reproducing the checks

Use the Left to Solve Lean 4.33.1 environment with the original statement module and Mathlib on the Lean search path. Include this folder on that path and run the commands below from it. The finite certificates can take several minutes to check.

```text
lean -j1 -o Foundation.olean Foundation.lean
lean -j1 -o Windows.olean Windows.lean
lean -j1 -o Certificates.olean Certificates.lean
lean -j1 -o Conclusion.olean Conclusion.lean
g++ -Wall -O3 -std=c++17 AllPhases.cpp -o AllPhases
./AllPhases 12000
```

The Lean files adapt the foundational lemmas from @anywheredoor (Left to Solve notes 863398–863400) and @Geespe's earlier scan. The upstream statement has an unproved body. Here the declaration is referenced only for its type. The axiom reports for the partial results are in [Audit.txt](Audit.txt).
