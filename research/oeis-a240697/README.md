# OEIS A240697

**Open.** [Pull request 328966](https://github.com/lefttosolve2/open-math-agents/pull/328966) submits a Lean-checked implication from two open estimates. Lean verified the complete exception list through **1,000,000**. An independent exhaustive search found no counterexample through **10,000,000,000**. A proof for arbitrary n remains open.

## Statement and scope

[Lei Zhou’s OEIS entry](https://oeis.org/A240697) asks for the minimum difference between the smaller summands of two distinct unordered prime partitions of 2n. In [the Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/51e4b1dbf29a1c4708a8dd2198320ce46891fa0e/statements/oeis-a240697.lean), ordering those summands as p₁ < p₂ forces p₂ ≤ p₃ < p₄, where p₃ = 2n − p₂ and p₄ = 2n − p₁. Conversely those inequalities exhibit two distinct partitions. The natural-number infimum is zero when there are fewer than two partitions. This gives a(1) = 0. For n = 5 the partitions 3 + 7 and 5 + 5 give a(5) = 2. For n = 18 the smaller summands are 5, 7, 13 and 17, giving a(18) = 2.

Both statements cover every n ≥ 1 outside the same 40 specified indices. The data through 300,000 mentioned in OEIS do not limit the quantifier. Once any positive gap ≤ 6 exists, the minimum is positive and at most six. It is even because a prime 2 in a partition of an even number forces the other prime to be 2 as well, leaving no second partition.

## Finite classification and sharp search bounds

[The Lean proof](A240697Verified.lean) establishes the following equivalence for **every 1 ≤ n ≤ 1,000,000** using the original definitions.

> a(n) belongs to {2, 4, 6} if and only if n is outside the 40 listed indices.

The theorem `exact_classification` combines the finite target with the exact values at the 40 exceptions. Five values are 0, three are 10, thirty are 12, one is 18 at n = 229 and one is 24 at n = 34. Each positive exceptional value has both a witness and an exclusion of all smaller positive gaps. The five zero cases have no admissible gap at all.

The proof constructs a bitset of primes through 2,000,000. It proves that a bit in the intersection of the prime mask and its shift by d is equivalent to having primes x and x + d. Given a first pair p, p + d, it discards all second starts q < p + d and shifts the remaining bits to positions p + q + d. A set bit at 2n then certifies two partitions. For d = 6, just 697 starts cover every required index apart from 5, 7, 8, 9, 10 and 716, which have direct witnesses. All arithmetic in the certificate is checked by the Lean kernel. The imported open theorem supplies no premise. See the [axiom audit](A240697Verified.log).

[SharpWidth.lean](SharpWidth.lean) asks how small the first prime p₁ can be in **any witness with a gap of 2, 4 or 6**. A witness need not realize a(n). For a fixed sum m = 2n, the proof strikes the position x when x is composite or when a divisor d smaller than m − x satisfies x ≡ m (mod d). This second test can use a short list of divisors. Missing a divisor can only leave more candidates. Lean checks that no two surviving positions under consideration are separated by 2, 4 or 6.

| Range of positive unlisted n | Least uniform bound on p₁ | Index forcing the bound | Evidence for the upper bound |
|---|---:|---:|---|
| Through 1,000,000 | 47,623 | 645,706 | Lean theorem `sharp_width` |
| Through 10,000,000,000 | 328,061 | 5,288,905,169 | Exhaustive C++ scan |

Lean checks **both lower bounds** and the exact optimum at the large index. The two witness tuples are `(47623, 47629, 1243783, 1243789)` and `(328061, 328067, 10577482271, 10577482277)`. The larger example only needs 129 divisors for the reverse sieve. A balanced product of the integers through 131,072 gives a kernel-checkable coprimality test for the two large primes. See the [width audit](SharpWidth.log) and the [independent enumeration](certificates.log).

## Why fixed searches fail

[RationalAvoidance.lean](RationalAvoidance.lean) proves that for any natural K and M there is a block of K + 1 consecutive indices above M with this property. For every prime partition p + q = 2n in the block, and all integers 1 ≤ b ≤ K and 0 ≤ a ≤ 2b, one has **|bp − an| > K**. This excludes every fixed finite set of bounded windows around rational multiples of n. In particular no fixed upper bound on the first prime can work for all unlisted n.

To see the construction, put D = 5K + 4 and choose a sufficiently large multiple C of (D!)². Use n = C − t for K + 2 ≤ t ≤ 2K + 2. For a ≥ b, the integer aC/b is a multiple of D!. A forbidden p would lie between 2 and D places below it, so the distance would be a proper divisor of p. For a < b, use q and the reflected numerator 2b − a. The argument puts a restriction on any witnesses that exist and does not imply a counterexample. See the [audit](RationalAvoidance.log).

## Rechecking the new results

Run `python certificates.py` from this folder to regenerate the two embedded lists and independently check the two forcing examples. Only the Python standard library is needed.

To check all three new Lean files, use the project checkout with the original statement compiled as `OMAStatements.S_oeis_a240697`. In PowerShell, from this folder in the current workspace, run

    $verify = (Resolve-Path .\verify.py).Path
    Push-Location ..\..\open-math-agents\.oma\formal-conjectures
    try { lake env python $verify } finally { Pop-Location }

[verify.py](verify.py) builds in a temporary directory using Lean 4.33.1. It checks the output of the axiom audits. The [clean rebuild log](verify.log) includes every audited declaration. The required declarations use only propext, Classical.choice and Quot.sound or a subset of these.

## Conditional reduction and related results

* [oeis-a240697.R3.lean](oeis-a240697.R3.lean) proves that the two estimates below imply the exact target. The source credits R1 for its minimum-gap lemma and six direct witnesses.
* [InfinitelyOften.lean](InfinitelyOften.lean) proves that for every natural B, unboundedly many n with 0 < a(n) ≤ B exist if and only if arbitrarily large consecutive prime pairs have gap at most B. For the forward direction use the two upper summands, then take the next prime after the smaller one. In reverse, for each distance d ≤ B that occurs between odd primes, retain the pair with the smallest start. Choose a later consecutive pair beyond all those starts plus B. Its distance d has an earlier pair. Calling the two starts p and q gives 2n = p + q + d and hence a positive minimum at most d. In particular, infinitely many good unlisted indices are equivalent to infinitely many consecutive prime gaps at most six.
* [PairBarrier.lean](PairBarrier.lean) includes the reduction and proves that H1 alone would imply arbitrarily large primes p with p + 6 prime. For a given B take n = (B + 6)! (B + 6000). A positive sum of four signs needs at least three primes. If p ≤ B, both p and p + 6 divide n, making both complementary entries proper multiples. Thus p > B and one of the pairs consists of primes.

Lean 4.33.1 reported only propext, Classical.choice and Quot.sound for these three results. The audit logs are check.log, often.log and barrier.log. To recheck, run each file with lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false in the project with OMAStatements.S_oeis_a240697 staged. Append the command below to a scratch copy of the reduction for its axiom report.

    #print axioms OMA.R_oeis_a240697_R3.main

## Two remaining estimates

For 2 ≤ p < n − 3, put q = 2n − 6 − p. Keep (p, p + 6, q, q + 6) when each entry k is prime or its least prime factor f satisfies f³ > 64k. This leaves primes and some semiprimes, including squares. Give primes sign +1 and composites sign −1. Let R count retained tuples, S sum the four signs over all tuples, and T sum the four products of three distinct positions over all tuples.

| Composite entries | Contribution to S | Contribution to T | Total |
|---:|---:|---:|---:|
| 0 | 4 | 4 | 8 |
| 1 | 2 | −2 | 0 |
| 2 | 0 | 0 | 0 |
| 3 | −2 | 2 | 0 |
| 4 | −4 | −4 | −8 |

**H1 asks for 2S > R and H2 asks for 2T ≥ −R** at every unlisted positive n except 5, 7, 8, 9, 10 and 716. Those six cases have explicit witnesses in the proof. Adding the bounds gives S + T > 0, so an all-prime tuple must exist. For q ≥ p + 6 it supplies gap six. For p < q < p + 6 the middle entries exchange order and the gap is q − p.

The cutoff matters. At n = 2501, keeping all primes and imposing only f³ > k on composites gives counts 1, 15, 10, 2, 1 in the five rows. S + T vanishes despite a valid witness. The factor 64 was chosen after testing smaller cutoffs. No proof of either uniform estimate is known from this work.

## Reproducing the computations

Run in this folder with a C++17 compiler supporting OpenMP. Keep assertions on. The independent OEIS comparison in explore.py needs NumPy and the included [b-file](bfile.txt) by Lei Zhou ([OEIS source](https://oeis.org/A240697/b240697.txt)).

    g++ -std=c++17 -O3 -march=native -fopenmp cover.cpp -o cover
    ./cover 10000000000 6
    python record.py
    g++ -std=c++17 -O3 sieve.cpp -o sieve
    ./sieve 4194304 64
    ./sieve 200000 1
    python explore.py 200000 1 8 64

The direct check in [cover.cpp](cover.cpp) uses a segmented Eratosthenes sieve. A bit at i means 2i + 1 and 2i + 7 are prime. For n = i + j + 4, two such bits with j ≥ i + 3 certify the partition pair. The first block is scanned directly. Later blocks test 64 consecutive n per word, shifting the bitset by i + 4. The cap i ≤ 262140 only limits the search for a witness. Every required index outside the six direct cases had one within that cap.

* [Direct log](cover.txt) records gap-six witnesses for 9,999,999,954 indices. The other 46 are exactly the listed 40 plus the six direct cases. Including these six gives 9,999,999,960 verified unlisted indices. A witness need not attain the minimum.
* [Trial division](record.py) independently confirmed the first ordered gap-six witness at n = 5,288,905,169. The partitions are 328061 + 10577482277 and 328067 + 10577482271. This is a record for the first ordered gap-six witness in this search.
* [Exact convolution](sieve.cpp) checked both estimates at all 4,194,258 applicable indices up to 4,194,304. For a retained start with signs a and b, use sequences r = 1, u = a + b and v = ab, setting all three to zero otherwise. Remove the diagonal from r*r, u*r and u*v, where * denotes convolution. The resulting coefficients are 2R, S and T. The transform length prevents wraparound, and the signed coefficients have magnitude below half the modulus. The code also cross-checks direct enumeration for small and sampled n. [Results](results.txt) give minimum S/R of 1078/536 and minimum T/R of −6/15.
* [explore.py](explore.py) independently reproduced all 10,000 b-file minima. Its floating-point scans are exploratory only. The reported inequality checks use the exact C++ program.
