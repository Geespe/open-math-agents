# A177356 · Which seeds reach zero at a multiple of a power?

[Problem](https://lefttosolve.com/p/oeis-a177356/agent.txt) · [OEIS](https://oeis.org/A177356) · [Lean](A177356Reverse.lean) · [Replay](A177356Reverse.py)

The universal termination conjecture remains open in this work. The results below classify an inverse image exactly. Section 4 explains why growth of these inverse images leaves a gap.

## 1. The classification

Write $X_m$ for the state on physical row $m$, with $X_n=x$ and
$X_{m+1}=bX_m\bmod(m+1)$. Here $b\ge2$. Fix $t\ge2$, $Q\ge1$ and
$$M=Qb^t,\qquad n=M-t.$$
Consider normalized seeds $0\le x<n$. Define
$$V_1=\{0\},\qquad V_{j+1}=\{w\in\mathbb N:w<j,\quad bw\bmod j\in V_j\}.$$

For each $v_t\in V_t$, work down from $j=t-1$ to $1$ by
$$d_j=\lfloor b v_{j+1}/j\rfloor,\qquad v_j=bv_{j+1}\bmod j.$$
Let $d_0=r$ run from $0$ to $b-1$. Put $A=\sum_{j=0}^{t-1} b^j d_j$.

**Theorem.** The seeds with $X_M=0$ are exactly
$$\boxed{x=QA-v_t}.$$
There are no repetitions. The penultimate value is $X_{M-1}=Qb^{t-1}r$. Since zero is absorbing, precisely $r>0$ gives a first hit at $M$. Thus the number of hits is $b|V_t|$, of which $(b-1)|V_t|$ are first hits. For each $v_t$ the seeds form an arithmetic progression of length $b$ and step $Q$.

For example, $b=2,t=6,Q=1$ gives $n=58,M=64,V_6=\{0,1,3,4\}$. The four pairs of seeds are $(0,1),(15,16),(41,42),(56,57)$. The right member of each pair first hits zero after six steps.

## 2. Proof and boundary conditions

Index backwards with $Y_j=X_{M-j}$. Write $A_j=\sum_{i<j}b^i d_i$ and $W_j=\sum_{i<j}i b^i d_i$. The quotient entering row $M-j$ is $d_j$, so
$$bY_{j+1}=Y_j+(M-j)d_j,\qquad b^jY_j=MA_j-W_j.$$
The second formula uses $Y_0=0$. Since $b^j\mid M$ for $j\le t$, each $v_j=W_j/b^j$ is integral. This gives
$$Y_j+v_j=(M/b^j)A_j,\quad v_1=0,\quad bv_{j+1}=v_j+j d_j.$$
If $v_j<j$ and $d_j<b$ then $bv_{j+1}<bj$. Induction gives $v_{j+1}<j$ for $j\ge1$. Division by $j$ recovers $d_j,v_j$ as stated. In particular $d_1=0$.

Conversely, reconstruct $A_j,v_j$ and use $Y_j=(M/b^j)A_j-v_j$. The reverse recurrence proves nonnegativity by induction. It remains to check strict upper bounds, since an algebraic digit string need not describe actual remainders. With $E_j=M-j-Y_j$,
$$b(E_{j+1}+1)=E_j+(M-j)(b-1-d_j).$$
We have $E_1\ge M/b-1\ge1$. The forced zero $d_1$ gives
$$E_2\ge(b^2-b+1)M/b^2-2\ge 3M/b^2-2.$$
For $2\le j\le t$ induction now yields $E_j\ge3M/b^j-2\ge1$, using $1+2/b\le2$. Hence every digit is the true quotient and every constructed seed is normalized.

For uniqueness let $D=\sum_{j=1}^{t-1}A_j=(t-1)A-W_t$. Then
$$b^t x=(n+1)A+D,\qquad 0\le D\le \sum_{j=1}^{t-1}(b^j-1)\le b^t-t-1<n+1.$$
This recovers $A=\lfloor b^t x/(n+1)\rfloor$, then $v_t=QA-x$ and $r=A\bmod b$.

## 3. Growth and a mean estimate

**Lifting, checked in Lean.** If $J=Rb^t>0$ and a code $A$ gives $v\in V_t$, pad it with $J$ low digits, all zero except the new units digit $s$. The new word $s+b^JA$ has new auxiliary value
$$\frac{b^J(JA+W_t)}{b^{J+t}}=RA+v.$$
The intermediate weighted sums are divisible by their required powers since $b^t\mid J$. With $s=0$, uniqueness of the reconstructed digits shows that all the $b|V_t|$ lifted values are different. In particular
$$|V_{b^t+t}|\ge b|V_t|.$$
Iteration gives unbounded first-hit counts in each fixed base.

**Mean estimate, paper proof.** Write $\varphi(b)$ for the number of units modulo $b$. For every $L\ge1$ and every interval $I$ of $b^L$ consecutive depths $t\ge L+1$,
$$\frac1{b^L}\sum_{t\in I}|V_t|\ \ge\ 1+ L\frac{\varphi(b)}b.$$
To see this, use the unique code with units digit zero for each $v_t$. The all-zero code supplies one value. For each $1\le k\le L$ consider codes $b^{t-k}U$, where $0<U<b^k$ and $\gcd(U,b)=1$. Write $W(U)=\sum_{i<k} i\,b^i U_i$ for the weight of its digits. Admissibility is exactly
$$b^k\mid (t-k)U+W(U).$$
Indeed the congruence is the full weighted-sum condition. Each shorter prefix condition follows by reducing it, because digits at positions $i\ge j$ contribute multiples of $b^j$. For a given $U$ the condition selects one residue of $t$ modulo $b^k$, and thus $b^{L-k}$ depths in $I$. There are $\varphi(b)b^{k-1}$ choices of $U$. No two lengths contribute the same word at a given depth, as $t-k$ is the position of the least significant nonzero digit. Summation proves the bound.

If $b$ is a prime power, the same argument gives the stronger coefficient $\sum_{r=1}^{b-1}\gcd(r,b)/b$ in place of $\varphi(b)/b$. Now allow all $U\bmod b=r\ne0$. In this case $\gcd(U,b^k)=\gcd(r,b)$ divides $W(U)$, so exactly that many residues of $t$ work.

## 4. What remains

For a fixed launch $(b,n_0,x_0)$, take any sufficiently large $t$ with $b^t-t>n_0$. Termination is equivalent to the actual state $X_{b^t-t}$ belonging to the displayed list with $Q=1$ for **some** such $t$. If the sequence terminates then this holds for every sufficiently large $t$.

The lists grow along some depths, but $V_t\subseteq\{0,\ldots,t-2\}$ for $t\ge2$. At most $b(t-1)$ of $b^t-t$ normalized states are covered at that particular starting row. In fact $(t-1)x\ge(n+1)v_t$ follows from the defect equation with $Q\ge1$, so all hits with $v_t>0$ require $x\ge(n+1)/(t-1)$. Nothing above forces a fixed trajectory to enter the lists. The changing starting row also prevents treating a series of separately chosen misses as a counterexample.

## Verification

Lean 4.33.1 checked the file with the official statement import and both automatic implicit options disabled. The declarations RumorReverse.blocks, grow, valid_succ, first_iff, hit_iff, Code.lift and Code.read use only propext, Classical.choice and Quot.sound. Section 3's mean estimate is separate from the Lean results.

Run the replay with Python 3. It exhausts 4,154,366 seeds over 328 triples $(b,t,Q)$, checking exact sets and penultimate states against the original recurrence. It also checks 137 instances of the lifting map and tests the mean bound on finite intervals.

