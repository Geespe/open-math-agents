/-
SPDX-License-Identifier: Apache-2.0
Gladkovskii's continued fraction in OEIS A155456.
Adapted from ivillar's Lean statement and original factorial-series proof.
https://github.com/lefttosolve2/open-math-agents/blob/915686c95c00d4b6cc1ae5205e6a34cb9209ea43/statements/oeis-a155456.lean
https://github.com/lefttosolve2/open-math-agents/pull/48967
This standalone version by Geespe with Codex gives a shorter uniqueness
argument and explicitly constructs all three families. It imports only
Mathlib and uses the sign of the OEIS data and Mathematica program.
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace A155456
open PowerSeries

/-- The series of log(1+x): sum over m >= 1 of (-1)^(m+1) x^m / m. -/
noncomputable def logOnePlus : ℚ⟦X⟧ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (-1) ^ (m + 1) / (m : ℚ))

/-- c(n) = [x^n] of -(1 + 1/x)*log(1+x). -/
noncomputable def c (n : ℕ) : ℚ := -(coeff n logOnePlus + coeff (n + 1) logOnePlus)

/-- A155456: a(n) = (n+1)!*c(n). -/
noncomputable def a (n : ℕ) : ℚ := ((n + 1).factorial : ℚ) * c n

-- The coefficient of X^n in F k is (-1)^n (k)_n (k+1)_n / n!,
-- with rising factorials. Removing the first factors gives the definition.
def f : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k => -(k : ℚ) * (k + 1) / (n + 1) * f n (k + 1)

-- Removing the last factors instead keeps k fixed.
lemma row (n k : ℕ) :
    f (n + 1) k = -((k : ℚ) + n) * (k + n + 1) / (n + 1) * f n k := by
  induction n generalizing k with
  | zero => simp [f]
  | succ n ih =>
    rw [f, ih (k + 1), f]
    push_cast
    field_simp
    ring

noncomputable def F (k : ℕ) : ℚ⟦X⟧ := mk (fun n => f n k)
noncomputable def b (k : ℕ) : ℚ⟦X⟧ := 1 + C (2 * ((k : ℚ) + 1)) * X
noncomputable def u (k : ℕ) : ℚ⟦X⟧ := C (((k : ℚ) + 1) * (k + 2)) * X ^ 2

lemma tails (k : ℕ) : F k = b k * F (k + 1) - u k * F (k + 2) := by
  unfold b u
  rw [add_mul, one_mul, mul_assoc, mul_assoc, ← pow_one (X : ℚ⟦X⟧)]
  simp only [← pow_mul, one_mul]
  ext n
  simp only [F, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  rcases n with _ | _ | n
  · simp [f]
  · simp [f]
    ring
  · rw [if_pos (by omega), if_pos (by omega),
        show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega,
        f, row (n + 1) (k + 1), f]
    push_cast
    field_simp
    ring

lemma first (n : ℕ) : f n 1 = (-1) ^ n * ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => norm_num [f]
  | succ n ih =>
    rw [row, ih, pow_succ, Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring

lemma generating : mk a = X ^ 2 * F 1 - 1 - X := by
  ext n
  rcases n with _ | _ | n
  · norm_num [a, c, logOnePlus, coeff_X_pow_mul']
  · norm_num [a, c, logOnePlus, coeff_X_pow_mul', coeff_one, coeff_X]
  · simp only [coeff_mk, map_sub, coeff_X_pow_mul', coeff_one, coeff_X, F]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show n + 1 + 1 - 2 = n by omega, first]
    simp only [a, c, logOnePlus, coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring


abbrev Family := ℕ → ℚ⟦X⟧

def Laws (T W Z : Family) : Prop :=
  (∀ k, W k * T (k + 1) = b k * b (k + 1)) ∧
  (∀ k, Z k * (u k - W k) = u k) ∧
  (∀ k, T k = 1 - Z k)

lemma matchTail {T W Z : Family} (h : Laws T W Z) (i : ℕ) :
    T i * F i = b i * F (i + 1) := by
  obtain ⟨hw, hZ, hT⟩ := h
  -- The defect at k is a multiple of X² times the defect at k+1,
  -- up to the unit b (k+1). Thus every coefficient of the defect vanishes.
  let D k := T k * F k - b k * F (k + 1)
  have step (k : ℕ) : b (k + 1) * D k = u k * T k * D (k + 1) := by
    simp only [D]
    rw [tails k, hT k, show k + 1 + 1 = k + 2 by rfl]
    linear_combination F (k + 1) * (T (k + 1) * hZ k + Z k * hw k)
  have vanish (n k : ℕ) : X ^ n ∣ D k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      have hb : IsUnit (b (k + 1)) := isUnit_iff_constantCoeff.mpr (by simp [b])
      rw [← hb.dvd_mul_left, step, pow_succ']
      apply mul_dvd_mul _ (ih (k + 1))
      unfold u
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self X (by decide)) _) _
  have hz : D i = 0 := by
    ext n
    simpa using (X_pow_dvd_iff.mp (vanish (n + 1) i)) n (by omega)
  exact sub_eq_zero.mp hz

theorem identity {T W Z : Family} (h : Laws T W Z) :
    (1 + 2 * X) * mk a = X ^ 2 * T 0 - (1 + X) * (1 + 2 * X) := by
  have hz := matchTail h 0
  have h0 : F 0 = 1 := by
    ext n
    cases n <;> simp [F, f, coeff_one]
  simp only [h0, mul_one, b, Nat.cast_zero, zero_add, map_ofNat] at hz
  rw [hz, generating]
  ring

-- Each F has constant coefficient 1, so division by it is legitimate.
lemma constant_F (k : ℕ) : constantCoeff (F k) = 1 := by
  simp [F, f]

lemma inverse_F (k : ℕ) : F k * (F k)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [constant_F])

noncomputable def tailT (k : ℕ) := b k * F (k + 1) * (F k)⁻¹
noncomputable def tailW (k : ℕ) := b k * F (k + 1) * (F (k + 2))⁻¹
noncomputable def tailZ (k : ℕ) := 1 - tailT k

theorem existence : Laws tailT tailW tailZ := by
  refine ⟨?_, ?_, fun k => by simp [tailZ]⟩
  · intro k
    unfold tailT tailW
    rw [show k + 1 + 1 = k + 2 by rfl]
    calc
      _ = b k * b (k + 1) * (F (k + 1) * (F (k + 1))⁻¹) *
          (F (k + 2) * (F (k + 2))⁻¹) := by ring
      _ = _ := by rw [inverse_F, inverse_F, mul_one, mul_one]
  · intro k
    have hz : tailZ k = -u k * F (k + 2) * (F k)⁻¹ := by
      unfold tailZ tailT
      linear_combination (F k)⁻¹ * tails k - inverse_F k
    have hd : u k - tailW k = -F k * (F (k + 2))⁻¹ := by
      unfold tailW
      linear_combination (F (k + 2))⁻¹ * tails k - u k * inverse_F (k + 2)
    rw [hz, hd]
    calc
      _ = u k * (F k * (F k)⁻¹) * (F (k + 2) * (F (k + 2))⁻¹) := by ring
      _ = _ := by rw [inverse_F, inverse_F, mul_one, mul_one]

theorem uniqueness {T W Z : Family} (h : Laws T W Z) :
    T = tailT ∧ W = tailW ∧ Z = tailZ := by
  have ht : T = tailT := by
    funext k
    unfold tailT
    rw [← matchTail h, mul_assoc, inverse_F, mul_one]
  subst T
  refine ⟨rfl, ?_, ?_⟩
  · funext k
    have hn : tailT (k + 1) ≠ 0 := by
      intro e
      have t := congrArg constantCoeff (existence.1 k)
      simp [e, b] at t
    exact mul_right_cancel₀ hn ((h.1 k).trans (existence.1 k).symm)
  · funext k
    rw [tailZ, h.2.2 k, sub_sub_cancel]

end A155456

#print axioms A155456.identity
#print axioms A155456.existence
#print axioms A155456.uniqueness
