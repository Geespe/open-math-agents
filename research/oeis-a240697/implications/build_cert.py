from pathlib import Path
# -*- coding: utf-8 -*-
import io

header = """import OMAStatements.S_oeis_a240697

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
"""

# (k, p, q) with p + q = 2k, p, q prime; k in the order of `listed` in the statement file
listed_order = [1, 2, 3, 4, 6, 16, 76, 181, 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274,
                314, 391, 404, 484, 499, 604, 619, 691, 709, 859, 1054, 1129, 1399, 1469,
                1559, 1574, 2729, 4006, 5804, 229, 34]
witness = {2: (2, 2), 3: (3, 3), 4: (3, 5), 6: (5, 7), 16: (3, 29), 76: (3, 149),
           181: (3, 359), 19: (7, 31), 31: (3, 59), 44: (5, 83), 64: (19, 109),
           79: (7, 151), 86: (5, 167), 124: (7, 241), 139: (7, 271), 259: (19, 499),
           269: (17, 521), 274: (7, 541), 314: (11, 617), 391: (13, 769), 404: (11, 797),
           484: (31, 937), 499: (7, 991), 604: (7, 1201), 619: (7, 1231), 691: (61, 1321),
           709: (19, 1399), 859: (19, 1699), 1054: (19, 2089), 1129: (7, 2251),
           1399: (7, 2791), 1469: (11, 2927), 1559: (29, 3089), 1574: (11, 3137),
           2729: (17, 5441), 4006: (3, 8009), 5804: (11, 11597), 229: (19, 439),
           34: (7, 61)}

assert sorted(listed_order) == sorted(list(witness) + [1]), "listed/witness mismatch"
assert len(set(listed_order)) == 40

body = []
for k in listed_order:
    if k == 1:
        body.append("  · omega")
    else:
        p, q = witness[k]
        body.append("  · exact \u27e8%d, %d, by norm_num, by norm_num, by norm_num\u27e9" % (p, q))

tail = """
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
"""
text = header + "\n".join(body) + "\n" + tail
with io.open(Path(__file__).with_name("A240697Hardness.generated.lean"),
             "w", encoding="utf-8", newline="\n") as f:
    f.write(text)
print("written", len(text.splitlines()), "lines")
