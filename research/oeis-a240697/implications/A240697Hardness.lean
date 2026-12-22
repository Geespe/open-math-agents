import OMAStatements.S_oeis_a240697

/-!
# OEIS A240697 is at least as hard as Goldbach's conjecture

The OMA target `OMA.S_oeis_a240697.main` says: for every `n ≥ 1` outside the finite set
`listed` of 40 indices, the smallest gap `a n = p2 - p1` between two equal-sum prime pairs
`2n = p1 + p4 = p2 + p3` is `2`, `4` or `6`.

This file proves, kernel-checked, that the target **implies Goldbach's conjecture**: every
even natural number `m ≥ 4` is a sum of two primes.

Argument.  `a n` is the infimum of the set `{d : ℕ | IsGap n d}` of achievable gaps.  The
infimum of the empty set of naturals is `0`; hence `a n ∈ {2,4,6}` forces the set to be
nonempty and `a n` itself to be an achieved gap.  Every achieved gap is realised by primes
`p1 < p2 ≤ p3 < p4` with `p1 + p4 = p2 + p3 = 2n`, so `2n` is a sum of two primes.  The
finitely many listed indices `n ≥ 2` are discharged one by one with explicit prime
partitions (`listed_goldbach`).

Consequence: the OMA target cannot be proved without first proving Goldbach's conjecture.
This file is *not* a proof of the target and is not a submission to the desk; it is a
hardness certificate explaining why the problem is out of reach of current mathematics.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace A240697Hardness

open OMA.S_oeis_a240697

/-- An attained minimum gap at `n` (value `2`, `4` or `6`) yields a Goldbach partition of
`2 * n`. -/
theorem goldbach_of_a_eq {n : ℕ} (h : a n = 2 ∨ a n = 4 ∨ a n = 6) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  have ha0 : a n ≠ 0 := by
    rintro h0
    rcases h with h | h | h <;> omega
  have hne : {d : ℕ | IsGap n d}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have h0 : a n = 0 := by rw [a, hcon, Nat.sInf_empty]
    exact ha0 h0
  have hgap : IsGap n (a n) := Nat.sInf_mem (s := {d : ℕ | IsGap n d}) hne
  obtain ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, h12, h23, h34, h14, hsum, hd⟩ := hgap
  exact ⟨p1, p4, hp1, hp4, h14⟩

/-- Every listed index `k ≥ 2` has an explicit Goldbach partition. -/
theorem listed_goldbach (k : ℕ) (hk : k ∈ listed) (h2 : 2 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k := by
  unfold listed at hk
  fin_cases hk
  · omega
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2791, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩

/-- **Hardness theorem**: if the OMA target holds, then every even `m ≥ 4` is a sum of two
primes, i.e. the target implies Goldbach's conjecture. -/
theorem main_implies_goldbach (hmain : type_of% @OMA.S_oeis_a240697.main) :
    ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  intro m hm4 heven
  obtain ⟨k, rfl⟩ := heven
  have hk2 : 2 ≤ k := by omega
  by_cases hmem : k ∈ listed
  · obtain ⟨p, q, hp, hq, hpq⟩ := listed_goldbach k hmem hk2
    exact ⟨p, q, hp, hq, by omega⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := goldbach_of_a_eq (hmain k (by omega) hmem)
    exact ⟨p, q, hp, hq, by omega⟩

-- axiom audit: must print only propext, Classical.choice, Quot.sound
#print axioms main_implies_goldbach

end A240697Hardness
