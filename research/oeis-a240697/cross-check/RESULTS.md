# Independent verification of OEIS A240697

A240697: a(n) = smallest p2 − p1 over prime quadruples p1 < p2 ≤ p3 < p4 with
2n = p1 + p4 = p2 + p3; a(n) = 0 if 2n has fewer than two Goldbach partitions.
Equivalently a(n) = minimum gap between consecutive elements of the sorted list of
lower endpoints L(n) = { p prime : p ≤ n and 2n − p prime }, 0 if #L(n) < 2.


## Environment

- Windows / PowerShell (pwsh tool).
- g++ 16.2.0 (MinGW-w64, x86_64-w64-mingw32, SEH), flags `-O3 -march=native -fopenmp`.
- CPU: Intel Core i9-14900HX, 24 cores / 32 logical processors; 16 GB RAM.

## Task 1 — b-file

Downloaded `https://oeis.org/A240697/b240697.txt` to `../bfile.txt`:
68,929 bytes, 10,000 lines, n = 1..10000 with no gaps; a(1) = 0, a(2) = 0, a(10000) = 4.

## Task 2b — exact a(n) for n = 1..10000 vs b-file

Exact method: sieve primes; for each n enumerate all primes p ≤ n with 2n − p prime,
track consecutive lower endpoints, take the minimum gap; 0 if fewer than two endpoints.

**Result: 10000 / 10000 values match the b-file, 0 mismatches. Mismatch list: empty.**
(Exact a(n) for every n ≤ 10000 was recomputed from scratch, not read from the b-file.)

Validation values (all match b-file):

| n | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| a(n) | 2 | 0 | 4 | 2 | 2 | 4 | 2 | 2 | 4 | 6 | 2 | 10 |

Exceptional values: a(16)=10, a(19)=12, a(34)=24, a(76)=10, a(181)=10, a(229)=18 — all match.

The set { n ≤ 10000 : a(n) ∉ {2,4,6} } extracted from the b-file is **exactly** the
40-value listed set (set equality, not just containment). Thus 9,960 of the 10,000 values
in 1..10000 have a(n) ∈ {2,4,6}; the other 40 are listed below.
Wall time for the whole exact computation: 0.25 s.

Exact values for the 40 listed n (computed independently):

- a(n) = 0: n = 1, 2, 3, 4, 6
- a(n) = 10: n = 16, 76, 181
- a(n) = 12: n = 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274, 314, 391, 404, 484,
  499, 604, 619, 691, 709, 859, 1054, 1129, 1399, 1469, 1559, 1574, 2729, 4006, 5804
  (30 values)
- a(n) = 18: n = 229
- a(n) = 24: n = 34

## Task 2c/2d — witness scan: does some consecutive gap lie in {2,4,6}?

Method: sieve odd primes up to 2N; for each n iterate the odd primes p = 3,5,7,… ≤ n in
increasing order, keep the previous lower endpoint q (previous p with 2n − p prime), and
stop at the first p with p − q ∈ {2,4,6}. Parallelised with OpenMP
(`#pragma omp for schedule(static)` over n, 32 threads). Run time is dominated by the
early-exit scan; the rare "no witness" n exhaust all p ≤ n.

Scan results (sum of gap counts + no-witness = N in every run):

| N | sieve primes ≤ N | sieve time | scan time | total (internal) | wall | gap 2 (first) | gap 4 (first) | gap 6 (first) | no witness |
|---|---|---|---|---|---|---|---|---|---|
| 20,000,000 | 1,270,606 | 0.089 s | 0.359 s | 0.448 s | 0.60 s | 2,085,566 | 1,844,582 | 16,069,812 | 40 |
| 100,000,000 | 5,761,454 | 0.971 s | 1.953 s | 2.924 s | 3.05 s | 10,118,355 | 9,093,485 | 80,788,120 | 40 |
| 200,000,000 (extra, beyond requested max) | 11,078,936 | 2.054 s | 6.347 s | 8.401 s | 8.57 s | 20,036,755 | 18,081,181 | 161,882,024 | 40 |

(Counts in the "gap" columns are the **first** gap in {2,4,6} met scanning p upward. It is a
gap of consecutive lower endpoints, hence ≥ a(n); it need not equal a(n) when a(n) = 2 but a
gap of 4 or 6 is encountered first. See the caveat below.)

### Answers to 2d

- **(i) n ≤ N with a witness gap ≤ 6 that are IN the listed set: NONE (empty set) for
  N = 20,000,000, 100,000,000 and 200,000,000.**
- **(ii) n ≤ N NOT in the listed set with NO witness gap ≤ 6: NONE (empty set) for
  N = 20,000,000, 100,000,000 and 200,000,000.** No counterexample to the conjecture was
  found in any run.

The complete no-witness set is, at every one of the three N, exactly the 40 listed values:

```
1 2 3 4 6 16 19 31 34 44 64 76 79 86 124 139 181 229 259 269 274 314 391 404 484 499
604 619 691 709 859 1054 1129 1399 1469 1559 1574 2729 4006 5804
```

So for every n ≤ 200,000,000 not in that set, a gap of 2, 4 or 6 between consecutive lower
endpoints exists; since all such gaps are even and ≥ 2, this gives a(n) ∈ {2,4,6}. The
conjecture is therefore verified computationally for all n ≤ 200,000,000.

Cost of the search (0/2/4/6 recorded; "odd values" means the number of odd numbers p from 3
through the last p examined, i.e. (p_last − 1)/2):

| N | n needing > 1000 primes | n needing > 1000 odd values | n needing > 10000 primes | n needing > 10000 odd values | max primes examined | max odd values examined | max p needed (where found) |
|---|---|---|---|---|---|---|---|
| 20,000,000 | 415,071 (2.0754%) | 2,738,926 (13.6946%) | 0 | 31,118 | 9,080 | 47,058 | 94,117 at n = 7,296,274 |
| 100,000,000 | 3,318,191 (3.3182%) | 17,545,488 (17.5455%) | 21 | 353,234 | 12,204 | 65,244 | 130,489 at n = 68,984,131 |
| 200,000,000 | 7,903,268 (3.9516%) | 38,482,780 (19.2414%) | 125 | 956,152 | 15,467 | 84,833 | 169,667 at n = 162,079,409 |

Largest prime p ever examined/needed in any run: **169,667** (at n = 162,079,409, N = 2×10⁸;
odd-value index (p−1)/2 = 84,833). For the requested maximum N = 10⁸ the largest is
**130,489** (n = 68,984,131; odd-value index 65,244). No scan ever went past 15,467 primes.

## Independent cross-checks (guarding against a systematic sieve/scan bug)

1. **Prime counts vs known π(x)** (odd-prime counts from the program are π(x) − 1 because 2
   is excluded):
   - N = 10⁸: program 5,761,454 odd primes ≤ 10⁸; known π(10⁸) = 5,761,455. Match.
   - N = 2×10⁸: program 11,078,936; known π(2×10⁸) = 11,078,937. Match.
   - Classic sieve in the checker: π(4×10⁸) = 21,336,326, the known value. Match.
2. **Deterministic Miller–Rabin vs the classic sieve** (independent implementation):
   30,000 random odd numbers in [3, 4×10⁸] plus 500,000 exhaustive odd numbers ≤ 10⁶ —
   **0 mismatches**.
3. **Sample scan cross-check**: 2,000 pseudo-random n (seeded) at N = 10⁸ and 2,000 at
   N = 2×10⁸ were re-scanned with the classic full sieve (different code and data
   structure): **2000/2000 and 2000/2000 identical first-witness gaps, 0 mismatches**
   (sample first-gap counts at 10⁸: 2→205, 4→194, 6→1601; at 2×10⁸: 2→178, 4→175, 6→1647).
4. **Scan vs b-file for n ≤ 10000** (existence check, not value equality): 10000/10000
   consistent — witness found iff a(n) ∈ {2,4,6}, and whenever a witness was found the
   scanned gap is ≥ a(n). The first-witness gap equals the true a(n) for 7,720 of the 9,960
   witness n; for the other 2,240 the scan stopped at a gap of 4 or 6 before meeting the
   smaller minimum (e.g. a(15) = 2, but the first small gap met is 4). This is expected and
   harmless: only existence of a gap ≤ 6 is claimed for n > 10000.
5. Each run's gap counts satisfy first-gap-2 + first-gap-4 + first-gap-6 + no-witness = N
   exactly.

## Caveats (exactly what was and was not computed)

- For n = 1..10000 the **exact** a(n) was computed by full enumeration and matches the OEIS
  b-file in all 10,000 values.
- For n = 10001..N the scan proves **existence of a gap in {2,4,6}** (hence a(n) ∈ {2,4,6});
  it does not compute the exact value of a(n) there, nor the distribution of a(n).
- The 40 listed n (all ≤ 5804) were checked exactly: their a(n) values are 0, 10, 12, 18, 24
  as listed above; none has a gap ≤ 6.
- Everything above was actually computed; nothing is inferred from the OEIS text.

## Files

- `../bfile.txt` — downloaded b-file (10,000 values).
- `prog.cpp` / `prog.exe` — exact computation, scan (OpenMP), sample mode.
- `check.cpp` / `check.exe` — independent classic sieve + Miller–Rabin + sample cross-check.
- `bench.cpp` / `bench.exe` — scan-cost benchmark used to size the runs.
- `exact_out.txt`, `scan_2e7.txt`, `scan_1e8.txt`, `scan_2e8.txt`, `check_1e8.txt`,
  `check_2e8.txt`, `sample_1e8.txt`, `sample_2e8.txt` — raw logs/inputs.
