import OMAStatements.S_oeis_a066023

/-!
The algebraic step for a full fiber of a polynomial of weight θd, θ ∈ [1,3].
Write h = θ - 1 and p i = (6/d)(aᵢ - t), b = 6t/d.
-/

namespace Geespe.Balance

private lemma mixed {x y h b : ℝ} (hh : 0 ≤ h)
    (hs : x+y = 6-7*b) (hl : -b ≤ x)
    (hx : -6*h ≤ x) (hx' : x ≤ 0) (hy : 0 ≤ y) (hy' : y ≤ h) :
    x^2+y^2 ≤ 6*h := by
  have t : -6*x+y ≤ 6 := by linarith only [hl,hs]
  linarith only [mul_le_mul_of_nonneg_right t hh,
    mul_le_mul_of_nonpos_right hx hx',mul_le_mul_of_nonneg_left hy' hy]

private lemma two {x y h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : x+y = 6-7*b) (hl : -b ≤ x) (hr : -b ≤ y)
    (hx : -6*h ≤ x) (hx' : x ≤ h) (hy : -6*h ≤ y) (hy' : y ≤ h) :
    x^2+y^2 ≤ 6*h := by
  rcases le_total 0 x with h1|h1 <;> rcases le_total 0 y with h2|h2
  · have t : x+y ≤ 6 := by linarith only [hb,hs]
    linarith only [mul_le_mul_of_nonneg_right t hh,
      mul_le_mul_of_nonneg_left hx' h1,mul_le_mul_of_nonneg_left hy' h2]
  · rw [add_comm]
    exact mixed hh (by rw [add_comm]; exact hs) hr hy h2 h1 hx'
  · exact mixed hh hs hl hx h1 h2 hy'
  · have t : -1 ≤ x+y := by linarith only [hb',hs]
    linarith only [mul_le_mul_of_nonneg_left t hh,
      mul_le_mul_of_nonpos_right hx h1,mul_le_mul_of_nonpos_right hy h2]

theorem full_fiber (p : Fin 7 → ℝ) {h b : ℝ} (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : ∑ i, p i = 6-7*b)
    (hl : ∀ i, -b ≤ p i) (hu : ∀ i, p i ≤ h)
    (h6 : p 6 = 0)
    (hsmall : h < 1 → (∀ i : Fin 7, 2 ≤ i.val → p i = 0) ∧
      -6*h ≤ p 0 ∧ -6*h ≤ p 1) :
    ∑ i, (p i)^2 ≤ 6*h := by
  rcases lt_or_ge h 1 with hx|hx
  · obtain ⟨hz,ha,hd⟩ := hsmall hx
    have hs' : p 0 + p 1 = 6-7*b := by
      simpa [Fin.sum_univ_succ, hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
        hz 5 (by decide), hz 6 (by decide)] using hs
    simpa [Fin.sum_univ_succ, hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
        hz 5 (by decide), hz 6 (by decide)] using
      two hh hb hb' hs' (hl 0) (hl 1) ha (hu 0) hd (hu 1)
  have hi (i : Fin 7) : (p i)^2 ≤ (h-b)*p i + b*h :=
    by linarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr (hl i))]
  have hw : 7*b ≤ 6+h := by linarith only [hb',hx]
  have hsum : p 0+p 1+p 2+p 3+p 4+p 5 = 6-7*b := by
    simp [Fin.sum_univ_succ,h6] at hs
    linarith only [hs]
  simp [Fin.sum_univ_succ,h6]
  linarith only [hi 0,hi 1,hi 2,hi 3,hi 4,hi 5,
    mul_le_mul_of_nonneg_right hw hb,congrArg (fun z : ℝ => (h-b)*z) hsum]

theorem identity_seven (w : Fin 7 → ℝ) (b : ℝ) (hs : ∑ i, w i = 6) :
    (∑ i, (w i)^2)/6+(1-b)^2+b^2/6 =
      1+(∑ i, (w i-b)^2)/6 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at hs ⊢
  linarith only [congrArg (fun z : ℝ => b*z) hs]

end Geespe.Balance

#print axioms Geespe.Balance.full_fiber
#print axioms Geespe.Balance.identity_seven
