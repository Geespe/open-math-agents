import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

namespace A240697Admissible

/-- Residues of x that make a member of x, x+6, b-x-6, b-x vanish. -/
def forbidden {p : ℕ} (b : ZMod p) : Finset (ZMod p) :=
  {0, -6, b, b - 6}

private theorem local_choice {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ x : ℕ, (x : ZMod p) ∉ forbidden (2 * (n : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  suffices h : ∃ x : ZMod p, x ∉ forbidden (2 * (n : ZMod p)) by
    obtain ⟨x, hx⟩ := h
    exact ⟨x.val, by simpa using hx⟩
  by_cases h : p ≤ 4
  · have h23 : p = 2 ∨ p = 3 := by
      interval_cases p <;> norm_num at *
    rcases h23 with rfl | rfl
    · exact (by decide : ∀ a : ZMod 2, ∃ x, x ∉ forbidden (2 * a)) n
    · exact (by decide : ∀ a : ZMod 3, ∃ x, x ∉ forbidden (2 * a)) n
  · have hcard : (forbidden (2 * (n : ZMod p))).card ≤ 4 := Finset.card_le_four
    have hlt : (forbidden (2 * (n : ZMod p))).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx⟩

/-- For every even target and every finite set of primes, the gap-six
configuration has a simultaneous residue avoiding divisibility by all of them. -/
theorem finite_sieve_survives (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ x : ℕ, ∀ p ∈ s, (x : ZMod p) ≠ 0 ∧ (x : ZMod p) + 6 ≠ 0 ∧
      2 * (n : ZMod p) - x - 6 ≠ 0 ∧ 2 * (n : ZMod p) - x ≠ 0 := by
  classical
  let a (p : ℕ) : ℕ := if hp : p.Prime then (local_choice hp n).choose else 0
  have hlocal (p : ℕ) (hp : p.Prime) :
      (a p : ZMod p) ∉ forbidden (2 * (n : ZMod p)) := by
    simpa [a, hp] using (local_choice hp n).choose_spec
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a id s
    (fun p hp => (hs p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).2 hne)
  refine ⟨x, fun p hp => ?_⟩
  have heq : (x : ZMod p) = (a p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hx p hp)
  have hgood := hlocal p (hs p hp)
  rw [← heq] at hgood
  simp only [forbidden, Finset.mem_insert, Finset.mem_singleton, not_or] at hgood
  obtain ⟨h0, h6, hb, hb6⟩ := hgood
  exact ⟨h0, fun h => h6 (by linear_combination h),
    fun h => hb6 (by linear_combination -h), fun h => hb (by linear_combination -h)⟩

#print axioms finite_sieve_survives

end A240697Admissible
