# A177356 · What a positive trajectory must do near certain rows

**Status.** The general termination conjecture remains open here. The first two results below have Lean proofs. Section 3 gives separate proofs on paper explaining the window lengths. The last section describes the checks and the missing step.

## Statement and notation

The [OEIS A177356 comment](https://oeis.org/A177356/internal) asks about every integer base \(b>1\), offset \(n>0\), and integer seed \(z_0\). The table of first-zero times specializes to base 2 and seed 1. The [Left to Solve statement](https://lefttosolve.com/p/oeis-a177356/agent.txt) asks whether some term is zero. One zero implies all later terms are zero. Every natural start is an integer start. In the other direction, reducing an arbitrary integer seed modulo \(n+1\) preserves the first update and every later one. If the representative is zero then the first update is zero as well. This establishes the equivalence with the natural-number Lean statement, including the case where Lean uses time zero.

Write \(X_{n+i}=z_i\), so the physical row of a state is its modulus after the first step. For \(m>n\) we have \(0\le X_m<m\) and
\[
 d_m=\left\lfloor\frac{bX_m}{m+1}\right\rfloor,\qquad
 X_{m+1}=bX_m-(m+1)d_m.
\]
The quotient \(d_m\) is a digit in \(0,\ldots,b-1\). A zero digit can occur while the state stays positive. For example, at \(b=2,n=15,z_0=1\), the first four outgoing digits are zero and the states after those steps are \(2,4,8,16\). The first zero state occurs at step 9.

Set \(a=b-1\), fix a row \(M>n\), let \(L\ge1\), and put \(B=b^L\). Use the next \(L\) digits \(e_j=d_{M+j-1}\) to form
\[
 A=\sum_{j=1}^L e_j b^{L-j},\qquad
 G=\sum_{j=1}^L j e_j b^{L-j},\qquad
 Y=X_{M+L}.
\]
Unrolling gives \(BX_M=MA+G+Y\). The elementary bounds needed below are
\[
 0\le A<B,\quad A\le G,\quad a(G+L)\le B-1+aA.
\]
For the last inequality, maximize \(G-A\) by setting all digits to \(a\). The resulting sum is \((B-1)/a-L\).

## 1. Intervals with no first zero

**Theorem.** Suppose \(X_M>0\). Let integers \(q,c\) satisfy
\[
 c\ge0,\qquad bc<q\le(c+1)a,\qquad b^{L+1}\mid qM+bc.
\]
Then
\[
 \boxed{a q\,Y\ \ge\ a q L+ab+b\big((c+1)a-q\big)(B-1).}
\]
In particular \(Y>L\). The next \(L\) steps contain no zero, since zero is absorbing.

**Proof.** The incoming step implies \(b\mid qX_M\), since \(b\mid qM\). Write \(qX_M=bv\) and \(qM+bc=bBs\). Then
\[
 bB(v-sA)=q(G+Y)-bcA.
\]
The right side is positive. Indeed \(G+Y>0\), since otherwise \(A=0\) and the unrolled equation gives \(X_M=0\). Also \(G+Y\ge A\) and \(q>bc\). Thus \(v-sA\ge1\). On the other hand
\[
 a\{q(G+L)-bcA\}
 \le q(B-1)+a(q-bc)A
 \le (qb-abc)(B-1).
\]
Combine these inequalities and rearrange. This proves the bound. The strict condition \(bc<q\) matters. For \(b=q=2,c=1,M=7,L=3\), entry with \(X_7=4\) from \(X_6=2\) gives zero at row 8.

This family includes the previously known case \(q=1,c=0\) from the December 16 notes of cphysics2001. The choice \(q=2a,c=1\) below also works at rows where \(b^{L+1}\) does not divide \(M\).

## 2. Digits on both sides of the midpoint

**Theorem.** Assume \(b\ge3\), \(L\ge2\), and take
\[
 M=\frac{b(b^L-1)}{2(b-1)}>n
\]
whenever this is an integer. Every even \(L\) works. A positive entry state \(X_M\) determines the following \(L\) digits uniquely by the identity
\[
 \boxed{A=\frac{2aX_M}{b}-1.}
\]
If the trajectory is positive through the window, there is a digit strictly below \(a/2\) and another strictly above \(a/2\) in the following number of steps.

| Base | Window starting with the exit from \(M\) |
| --- | ---: |
| Even \(b\ge4\) | \(L+1\) |
| Odd \(b\ge3\) | \(2L+1\) |

Consequently a trajectory staying positive forever has both strict signs arbitrarily late. This rules out any trajectory whose quotient digits eventually stay on either one side of the midpoint.

**Proof of the code formula.** Apply Section 1 with \(q=2a,c=1,s=1\). This gives \(Y>L\) and \(v-A\ge1\). The upper estimate there reduces to \(2a(G+L)-bA\le b(B-1)\). Since \(Y<M+L\),
\[
 bB(v-A)=2a(G+Y)-bA < b(B-1)+2aM=2b(B-1).
\]
Thus \(v-A=1\).

**Proof of the crossing.** Center the state using \(R_m=2aX_m-am-b\). Then
\[
 R_{m+1}=bR_m+a(m+1)(a-2d_m),\qquad
 2R_{M+L}=\sum_{j=1}^L (2aj-b)(a-2e_j)b^{L-j}.
\]
The second formula follows by substituting \(2aX_M=b(A+1)\) in the unrolled recurrence. All coefficients \(2aj-b\) are positive. Also \(R_m\equiv-1\bmod a\), so \(R_m\ne0\).

If all digits are at least the midpoint, \(R_{M+L}<0\). Each further digit on that side keeps the sign and multiplies the magnitude by at least \(b\). For digits all at most the midpoint the signs reverse. Either way \(L+1\) such additional steps force magnitude at least \(bB\). On a positive row \(|R_m|<am\). But \(a(M+2L+1)<bB\), using \(b^L\ge4L+1\) for \(b\ge3,L\ge2\). This is impossible.

For even \(b\), every digit differs strictly from the midpoint. The first summand alone gives \(|R_{M+L}|\ge(b-2)b^{L-1}/2\ge2\) under the one-sided assumption. A digit at least \(b/2\) requires \(2X_m\ge m+1\), hence \(R_m\ge-1\). A digit below \(b/2\) requires \(2X_m<m+1\), hence \(R_m<-1\). The next digit must therefore cross.

The centering idea extends the earlier Geespe notes on rows with denominator \((b-1)^2\). The denominator \(2(b-1)\) fixes the midpoint uniformly, including when \(b\) is even.

## 3. How long the wait can be

These constructions concern the local window starting on row \(M\). They allow a new launch on row \(M-1\) for each \(L\).

**Even bases.** The length \(L+1\) is sharp for every even \(b=2h\ge4\) and every \(L\ge4\). Let \(S=(B-1)/a\) and \(M=hS\). Here \(S\) is odd. Take \(X_M=h^2\), possible because \(\gcd(b,M)=h\) divides \(h^2\). The code is \(ah-1=(h-1)b+(h-1)\), so the first \(L\) digits are \(L-2\) zeros and two copies of \(h-1\). The unrolling gives \(Y=M+h^2-G\). The next digit is \(a\) with positive remainder because
\[
 b(G-h^2)+a(L+1) < bahL \le M.
\]
Indeed \(G\le L(ah-1)\) gives the strict inequality, while \(b^{L-2}\ge aL\) gives the second. The latter holds at \(L=4\) and then by induction. For example, \(b=4,L=4,M=170,X_M=4\) gives digits \(0,0,1,1,3\) and ends at 107.

**Odd bases.** For each fixed odd \(b\) the leading constant 2 cannot be decreased. Choose \(L\) divisible by 4. Then \(M\) is divisible by \(2b\), since each group of four consecutive powers of an odd number has sum divisible by 4. Start with \(X_M=M/2\), obtainable from \(X_{M-1}=M/(2b)\). Write \(h=a/2\). Now \(A=(B-1)/2-1\), so the first \(L\) digits are \(L-1\) copies of \(h\) followed by \(h-1\). The centered endpoint is \(R_{M+L}=2aL-b>0\).

For any \(K\ge0\) with
\[
 b^K(2aL-b)+b < a(M+L+1)
\]
the next \(K\) digits all equal \(h\) and the states stay positive. Indeed, a proposed central digit gives next centered value \(bR_m\) and the proposed state satisfies \(2aX_{m+1}=a(m+1)+b+bR_m\). The displayed inequality places it strictly between zero and \(m+1\) at each step. The largest such \(K\) is \(L-\log_b L+O_b(1)\). Thus a positive interval of length \(2L-\log_b L+O_b(1)\) can have no digit above the midpoint. This establishes sharpness of the leading constant for the local bound.

## 4. Verification and the unresolved step

* [A177356Midpoint.lean](A177356Midpoint.lean) imports the official statement module. Lean 4.33.1 checked §1 and §2 with automatic implicit variables disabled. The declarations `RumorMid.protected_interval`, `midpoint_window`, `alignment`, `crossing` and `every_tail` use only `propext`, `Classical.choice` and `Quot.sound`. The file is independent of the upstream conjecture's proof placeholder.
* [A177356Midpoint.py](A177356Midpoint.py) replays integer examples independently. It checks 460,502 incoming states at the midpoint rows for bases 3 through 70, even lengths 2 through 16 and \(M\le400{,}000\). Of these, 460,368 stay positive through the required window. It also checks 2,263,041 instances of §1 and 6,123 examples from §3.
* The full target would require excluding a single trajectory that crosses the midpoint repeatedly while avoiding zero. The prescribed windows occur far apart, and no estimate above links their outcomes in a way that forces a zero between them. In particular, varying the launch with \(L\) in §3 cannot give an infinite counterexample.

