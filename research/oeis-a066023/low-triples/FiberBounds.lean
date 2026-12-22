import Mathlib

/-!
Arithmetic consequences of the two trace identities for A066023.
The hypotheses here are supplied by the geometric argument in the accompanying note.
This file does not assume the OEIS conjecture or use the upstream declaration.
-/

namespace FiberBounds

/-- The negative sign at the second pole is essential. -/
theorem two_poles {u v c : ℝ} (hu : 0 < u)
    (h₁ : u + v = 2*c) (h₂ : u^2 + v^2 = 2*c) (hc : 3*c ≤ 1) :
    0 < c ∧ v < 0 ∧ (u-c)^2 = c*(1-c) ∧ u ≤ (1+Real.sqrt 2)/3 := by
  have cp : 0 < c := by nlinarith [sq_pos_of_pos hu, sq_nonneg v]
  have hprod : u*v = c*(2*c-1) := by
    nlinarith [congrArg (fun y : ℝ => y^2) h₁]
  have hn : u*v < 0 := by
    rw [hprod]
    exact mul_neg_of_pos_of_neg cp (by linarith)
  have vn : v < 0 := by
    by_contra! h
    exact hn.not_ge (mul_nonneg hu.le h)
  have sq : (u-c)^2 = c*(1-c) := by
    nlinarith [congrArg (fun y : ℝ => y^2) (show v = 2*c-u by linarith)]
  refine ⟨cp, vn, sq, ?_⟩
  have b : 9*(u-c)^2 ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-3*c by linarith) (show 0 ≤ 2-3*c by linarith)]
  have l : 3*(u-c) ≤ Real.sqrt 2 := by
    by_contra! h
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      mul_pos (sub_pos.mpr h) (show 0 < 3*(u-c)+Real.sqrt 2 by
        linarith [Real.sqrt_nonneg 2])]
  linarith

theorem one_pole {u c : ℝ} (hu : 0 < u)
    (h₁ : u = c) (h₂ : u^2 = c) (hc : 3*c ≤ 1) : False := by
  have hv := (two_poles (u := u) (v := u) hu (by linarith) (by linarith) hc).2.1
  exact (not_lt_of_ge hu.le) hv

/-- At least one low label has mass above the common high mass
when that common mass is small. -/
theorem subcubic {d e t a b c : ℕ} (he : e < 3*d)
    (h : a+b+c+4*t = d)
    (ha : d+6*a ≤ e+6*t) (hb : d+6*b ≤ e+6*t)
    (hc : d+6*c ≤ e+6*t) : 0 < t ∧ 3*d ≤ e + 14*t := by
  omega

/-- If all high counts vanish at cubic growth, all four low counts
must be positive, except for the equal three-way split. -/
theorem four_counts {d a b c f : ℕ}
    (hs : a+b+c+f = d) (ha : 3*a ≤ d) (hb : 3*b ≤ d)
    (hc : 3*c ≤ d) (hf : 3*f ≤ d) (hpos : 0 < f) :
    (0 < a ∧ 0 < b ∧ 0 < c) ∨
    (3*f = d ∧ ((a = 0 ∧ b = f ∧ c = f) ∨
      (b = 0 ∧ a = f ∧ c = f) ∨ (c = 0 ∧ a = f ∧ b = f))) := by
  omega

/-- Four labels at cubic growth with positive common high mass
force the unique limiting configuration. -/
theorem one_other_label {d t f : ℕ}
    (hs : f+3*t = d) (ht : 6*t ≤ d)
    (hf : 3*f ≤ d+3*t) : 6*t = d ∧ f = 3*t := by
  omega

end FiberBounds

#print axioms FiberBounds.two_poles
#print axioms FiberBounds.one_pole
#print axioms FiberBounds.subcubic
#print axioms FiberBounds.four_counts
#print axioms FiberBounds.one_other_label

