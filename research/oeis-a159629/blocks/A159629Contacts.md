# Adjacent mergers and crossings of the line \(4n\) in A159629

**The full conjecture remains open.** I proved that adjacent seeds can first merge arbitrarily late. The proof does not establish that the merged walk eventually agrees with the walk starting at 4. A separate computation checks that every \(m\ge43\) stays strictly above \(4n\) through \(n=6\,400\,160\,001\).

## The target

In [A159629, comment and formula](https://oeis.org/A159629), let \(c\) be [A002828](https://oeis.org/A002828), the minimum number of squares summing to its argument. The walk \(S_m\) has first term \(m^2\), and \(S_m(n+1)\) is the smallest integer greater than \(S_m(n)\) with label \(c(n+1)\). The conjecture asks whether every \(m>2\) eventually agrees with \(S_2\).

The Lean declaration uses natural numbers and writes \(S_m(n)\) as `seq (m^2) (n-1)` for \(n\ge1\). For instance, \(S_2(1)=4\), \(S_2(2)=5\), and the first seed under consideration is \(m=3\) with \(S_3(1)=9\). The formula \(c(4x)=c(x)\) gives arbitrarily large candidates for each next term. Any eventual cutoff has a least possible value by well-ordering. Conversely the least cutoff is a witness for the Lean existential. The [edit history](https://oeis.org/history?seq=A159629) corrects a value to 136 without changing the question.

## An infinite family of mergers

**Theorem** (Lean `late_mergers`). Given any \(T\), there is a seed \(j>T\) such that \(S_j(n)\ne S_{j+1}(n)\) for every \(1\le n\le T\), but the two walks agree from some point onward.

Here is the counting argument. Write \(R_j(k)=\sqrt{S_j(k^2)}\), an integer because positive squares are precisely the numbers with label 1. Fix \(k\ge1\). The map \(j\mapsto R_j(k)\) is nondecreasing. A strict increase costs at least one unit. Let \(P(k,m,B)\) be the number of indices \(m\le j<B\) with \(R_j(k)=R_{j+1}(k)\). Each equality is permanent by the deterministic recursion. Counting strict increases gives
\[
 B-m-P(k,m,B)\le R_B(k)-R_m(k).
\]
The previously verified translation estimate gives \(R_B(k)=B+k-1\) for \(B\ge F(k-1)\), where \(F(t)=2t^2+6t+8\). It follows that
\[
 P(k,m,B)\ge R_2(k)-k-m+1\qquad (2\le m\le B).
\]

For any \(k^2<4^q\), the earlier displacement bound gives \(k^2\le(6q+2)(R_2(k)^2-k^2)\). Since \(R_2(k)\le2k\), this implies
\[
 k\le(18q+6)(R_2(k)-k).
\]
In particular set \(L=\lfloor\log_4 m\rfloor\), \(k=448m(L+1)\), \(B=F(k-1)\), and \(q=4L+12\). Then \(k^2<4^q\) and \(R_2(k)-k\ge2m\). There are **at least \(m+1\) distinct adjacent pairs** with lower seed in \([m,B)\) merged by input \(k^2\). Pairs may share a seed. This is `many_pairs` in the Lean file.

Taking \(m=F(T)\) ensures that every such pair is still distinct at \((T+1)^2\), since the two roots there are \(j+T\) and \(j+1+T\). A prior meeting would have persisted. This proves the theorem.

If a single seed never meets the base, monotonicity keeps all larger seeds strictly above it forever. Applying the theorem beyond that seed shows that a negative answer is equivalent to arbitrarily late adjacent mergers whose common walk stays above the base at every index. This is `above_base_iff`.

## A constraint on every first crossing

If a seed \(m>2\) meets the base, it first reaches or falls below \(4n\) at some \(n=k^2+h\), with \(m-2\le k\), \(1\le h\le2k+1\). This follows from \(S_2(n)\le4n\), persistence of the bound \(4n\) after contact, and \(R_m(k+1)\ge m+k\). At the first crossing the slack \(4n-S_m(n)\) is 0, 1 or 2. At the preceding square the output is at least \((2k+1)^2\), so strict increase gives \(3h\ge4k+1\).

The new bound in `first_contact` strengthens this restriction. Define
\[
 W(k,R)=4R\big(\lfloor\sqrt{2(k+1)R}\rfloor+R\big).
\]
For all positive integers \(R\le k\) and integers \(q\ge0\) with
\[
 3(k^2+h)\,4389^2\le R^8,\qquad W(k,R)\le2\cdot4^q,
\]
a necessary condition is
\[
 h\le(6q+2)(3h-4k)+2(4^q-1).
\]
In particular, if \(3(k+1)^2\,4389^2\le R^8\) and \(6\cdot4^q\le k\), the same width condition implies \(3h\ge4k+k/(6q+2)\). The Lean result is `late_contact_bound`. Choosing \(R\) to be the smallest integer with \(R^8\ge3(k+1)^2\,4389^2\) gives \(W=O(k^{7/8})\). Choosing the smallest eligible \(q\) then makes the last conditions valid for all sufficiently large \(k\). Hence the earliest possible crossing is delayed by at least a constant times \(k/\log k\) beyond \(4k/3\). This asymptotic interpretation is in ordinary mathematics.

### Why the extra restriction holds

* A constant offset \(d>0\) over a run means \(c(x+i)=c(x+i+d)\). For a prime \(p\equiv3\bmod4\), any sum of two squares divisible by \(p\) has both coordinates divisible by \(p\). Dividing the norm by \(p^2\) therefore gives another sum of two squares.
* Suppose the labels agree for \(0\le i\le W(k,R)\) with \(k^2\le x<(k+1)^2\). If \(Q=p^e\), \(Q^2\mid d\), and \(Qp\le R\), put \(D=d/Q^2\). Choose residues \(a,b\) with \(a^2+b^2+D\equiv0\bmod p\), ordering them so \(b=0\bmod p\) implies \(a=0\bmod p\). Such a representation exists over the finite field. Pick \(u\equiv a\) with \(k-R<Qu\le k\), then \(v\equiv b\) with \(Qv\) just above \(\sqrt{x-(Qu)^2}\). Both \(Q^2(u^2+v^2)\) and \(Q^2(u^2+(v+p)^2)\) lie in the run. This is the spacing lemma `trial_points`.
* The two translated values are also sums of two squares. After division by \(Q^2\), both are divisible by \(p\), hence by \(p^2\). Subtracting gives \(p^2\mid p(2v+p)\). Thus \(p\mid v\), then \(p\mid u\) and \(p^2\mid D\). Iteration forces \(p^{2\lfloor\log_p R\rfloor}\mid d\) for every such prime. For \(3,7,11,19\) the product of the primes is 4389. Consequently \(d\cdot4389^2>R^8\), contradicting the size bound. This argument uses only the labels and modular arithmetic.
* For offsets not divisible by \(4^q\), use the earlier bound from Legendre's three-square theorem. For multiples of \(4^q\), use the run bound \(W(k,R)\). The offset is nondecreasing, so each offset occurs in at most one run. Summing the bounds in an interval \((a,b]\) gives at most \((6q+2)(b-a)+2(4^q-1)\) positions by `interval_budget`. From the preceding square up to but excluding the first contact, the \(h\) offsets lie in \((3k^2+4k,3(k^2+h)]\). Substitution gives the claimed inequality.

## Where this leaves the conjecture

The first-contact bound still permits \(h=2k+1\) for arbitrarily large \(k\). The adjacent pairs counted above may form many different eventual classes. Neither result rules out a later merger with \(S_2\).

The [finite scan](ContactScan.cpp) checks the lowest possible starting square above \(4k^2\). Start at \((2k+1)^2\) and read the \(2k\) interior input labels greedily in the open interval ending at \((2k+2)^2\). A hit at or below \(4n\) permits completion by taking \(4i\) for each subsequent index \(i\). Conversely, if all interior labels fit, the terminal square is a hit. By monotonicity, failure excludes all larger starting roots. The induction from these block tests to separation is verified in `band_separation`.

The scan finds exactly 19 successes for \(1\le k\le80\,000\), the last at 96. Since \(S_{43}(97^2)=196^2>4\cdot97^2\), every \(m\ge43\) stays strictly above \(4n\) for \(1\le n\le80\,001^2\). In contrast, every \(25\le m\le42\) first reaches \(4n\) at \(n=7392\). Reaching this line alone does not establish a meeting with the base.

The scan is outside Lean. It checks the label generator against a minimum-square recurrence through 100,000, reproduces all 63 OEIS values, and compares the early stopping test to a direct walk through block 150. The [output](ContactScan.txt) records the results. To reproduce it, compile `g++ -std=c++17 -O3 ContactScan.cpp -o ContactScan` and run `./ContactScan 80000`.

The [Lean file](A159629Contacts.lean) imports the project statement and bundles all helper proofs. It was checked with Lean 4.33.1 using the existing project environment. The [axiom audit](ContactsAudit.log) reports only the three permitted axioms. The file reuses the workspace proofs in A159629Reverse.lean and A159629GapCounts.lean, including the initial lemmas by @anywheredoor and the three-square theorem credited in the source. No proof of the original declaration is claimed.
