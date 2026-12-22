import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RumorSymbolic

def Q (t : ℕ) : ℤ := 2 ^ (t + 1)

def advance (b k : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let E := ((k : ℤ) + 1) * (p.1 - p.2)
  let R := (2 * (b : ℤ) * p.1 + p.2 - p.1) % Q (k + 1)
  (if R = 0 ∧ E < 0 then Q (k + 1) else R, E)

def coeff (b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => advance b k (coeff b k)

private theorem q_pos (k : ℕ) : 0 < Q k := by unfold Q; positivity

private theorem q_succ (k : ℕ) : Q (k+1) = 2 * Q k := by
  unfold Q
  rw [pow_succ _ (k+1), mul_comm]

theorem slope_bounds (b k : ℕ) : 0 ≤ (coeff b k).1 ∧ (coeff b k).1 ≤ Q k := by
  cases k with
  | zero => change (0:ℤ) ≤ 1 ∧ 1 ≤ 2; decide
  | succ k =>
    dsimp only [coeff, advance]
    split
    · exact ⟨(q_pos _).le, le_rfl⟩
    · exact ⟨Int.emod_nonneg _ (q_pos _).ne', (Int.emod_lt_of_pos _ (q_pos _)).le⟩

private theorem periodic (b k : ℕ) (hk : k ≤ 6) :
    coeff b k = coeff (b % 64) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [coeff, ih (by omega)]
    let p := coeff (b % 64) k
    change advance b k p = advance (b % 64) k p
    have h128 : (2 * (b : ℤ)) % 128 = (2 * ((b % 64 : ℕ) : ℤ)) % 128 := by omega
    have hd : Q (k + 1) ∣ 128 := by
      have : k < 6 := by omega
      interval_cases k <;> decide
    have hmod : 2 * (b : ℤ) ≡ 2 * ((b % 64 : ℕ) : ℤ) [ZMOD Q (k+1)] :=
      Int.ModEq.of_dvd hd h128
    have heq : (2 * (b : ℤ) * p.1 + p.2 - p.1) % Q (k+1) =
        (2 * ((b % 64 : ℕ) : ℤ) * p.1 + p.2 - p.1) % Q (k+1) :=
      ((hmod.mul_right p.1).add_right p.2).sub_right p.1
    unfold advance
    rw [heq]

private def escaped (k : ℕ) (e : ℤ) : Prop := e < -Q k ∨ 2 * Q k < e

private instance (k : ℕ) (e : ℤ) : Decidable (escaped k e) := by
  unfold escaped
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem small :
    ∀ r : Fin 64, (∀ t : Fin 7, coeff r t ≠ (0,0)) ∧
      (∀ t : Fin 4, |(coeff r t).2| ≤ 16 * (t.val.factorial : ℤ) - 4 * (2:ℤ)^t.val) ∧
      escaped 6 (coeff r 6).2 := by decide

private theorem escaped_next (b k : ℕ) (hk : 4 ≤ k) (he : escaped k (coeff b k).2) :
    escaped (k+1) (coeff b (k+1)).2 := by
  obtain ⟨hs0, hs1⟩ := slope_bounds b k
  have hkk : (4:ℤ) ≤ k := by exact_mod_cast hk
  have hq := q_pos k
  change (coeff b k).2 < -Q k ∨ 2 * Q k < (coeff b k).2 at he
  unfold escaped
  rw [q_succ]
  change ((k:ℤ)+1) * ((coeff b k).1 - (coeff b k).2) < -(2 * Q k) ∨
    2 * (2 * Q k) < ((k:ℤ)+1) * ((coeff b k).1 - (coeff b k).2)
  rcases he with he | he
  · right
    have hd : Q k < (coeff b k).1 - (coeff b k).2 := by omega
    calc
      2 * (2 * Q k) < 5 * ((coeff b k).1 - (coeff b k).2) := by omega
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right <;> omega
  · left
    have hd : (coeff b k).1 - (coeff b k).2 < -Q k := by omega
    calc
      _ ≤ 5 * ((coeff b k).1 - (coeff b k).2) := by
        apply mul_le_mul_of_nonpos_right <;> omega
      _ < _ := by omega

private theorem escapes (b k : ℕ) (hk : 6 ≤ k) : escaped k (coeff b k).2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [periodic b 6 (by decide)]
    exact (small ⟨b%64, by omega⟩).2.2
  | succ k hk ih => exact escaped_next b k (by omega) ih

theorem nonzero_pair (b k : ℕ) : coeff b k ≠ (0,0) := by
  by_cases hk : k ≤ 6
  · rw [periodic b k hk]
    exact (small ⟨b%64, by omega⟩).1 ⟨k, by omega⟩
  · intro h
    have he := escapes b k (by omega)
    unfold escaped at he
    rw [h] at he
    have hq := q_pos k
    dsimp at he
    omega

private theorem error_strong (b k : ℕ) :
    |(coeff b k).2| ≤ 16 * (k.factorial : ℤ) - 4 * (2:ℤ)^k := by
  induction k with
  | zero => change |(0:ℤ)| ≤ 16 * (Nat.factorial 0 : ℤ) - 4 * 2^0; decide
  | succ k ih =>
    by_cases hk : k + 1 ≤ 3
    · rw [periodic b (k+1) (by omega)]
      exact (small ⟨b%64, by omega⟩).2.1 ⟨k+1, by omega⟩
    · obtain ⟨hs0, hs1⟩ := slope_bounds b k
      have he : |(coeff b k).1 - (coeff b k).2| ≤
          (coeff b k).1 + |(coeff b k).2| := by
        simpa [abs_of_nonneg hs0] using abs_sub (coeff b k).1 (coeff b k).2
      have hq : Q k = 2 * (2:ℤ)^k := by unfold Q; rw [pow_succ, mul_comm]
      rw [hq] at hs1
      have hd : |(coeff b k).1 - (coeff b k).2| ≤ 16 * (k.factorial : ℤ) - 2 * (2:ℤ)^k := by omega
      change |((k:ℤ)+1) * ((coeff b k).1 - (coeff b k).2)| ≤ _
      rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ k + 1 by positivity), Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add_one, pow_succ]
      have hfour : (4:ℤ) ≤ k+1 := by omega
      have hp : 0 ≤ (2:ℤ)^k := by positivity
      calc
        _ ≤ ((k:ℤ)+1) * (16 * (k.factorial:ℤ) - 2 * (2:ℤ)^k) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hfour) hp]

theorem error_bound (b k : ℕ) : |(coeff b k).2| ≤ 16 * (k.factorial : ℤ) := by
  have h := error_strong b k
  have hp : 0 ≤ (2:ℤ)^k := by positivity
  omega

end RumorSymbolic
