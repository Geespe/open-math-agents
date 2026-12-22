# A240697 and Goldbach’s conjecture

The implication below leaves the conjecture open. The later [finite classification and sieve estimates](../README.md) give the current computational bounds.

## The hardness theorem (machine-checked)

File: `A240697Hardness.lean` (compiled in the
`.oma/formal-conjectures` checkout after staging `statements/oeis-a240697.lean` as
`OMAStatements/S_oeis_a240697.lean`).

```lean
theorem main_implies_goldbach (hmain : type_of% @OMA.S_oeis_a240697.main) :
    ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m
```

`#print axioms main_implies_goldbach` prints exactly
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no other axiom. The proof does
not use the target's (sorry) proof, only its statement.

**Argument.**
1. `a n = sInf S` with `S = {d | IsGap n d}`. If `S = ∅` then `a n = 0` (`Nat.sInf_empty`).
   Hence `a n ∈ {2,4,6}` forces `S.Nonempty`, and then `Nat.sInf_mem` gives
   `IsGap n (a n)`.
2. `IsGap n d` unfolds to primes `p1 p2 p3 p4` with `p1 + p4 = 2n`; this is a Goldbach
   partition of `2n`. (Moreover `p1 < p2 ≤ p3 < p4` gives *two distinct* partitions
   `p1 + p4` and `p2 + p3` of `2n`.)
3. For the finitely many `n ∈ listed` with `n ≥ 2` the lemma `listed_goldbach` supplies
   explicit prime partitions (e.g. `4 = 2+2`, `32 = 3+29`, `38 = 7+31`, …,
   `11608 = 11+11597`), verified by `norm_num`.
4. Given even `m ≥ 4`, write `m = k + k`; if `k ∉ listed` the target gives
   `a k ∈ {2,4,6}` and step 1–2 give a partition of `m`; if `k ∈ listed` use step 3.

For every unlisted index the target would give at least two distinct partitions. The implication does not establish either conjecture.
