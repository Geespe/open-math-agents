import Mathlib

/-!
The arithmetic behind the auxiliary polynomials for A066023.
Here x = n + 1, y = m + 1, so f x is the cyclotomic factor of n^7 + 1.
This file is independent of the numerical interval verification.
-/
namespace TwoLabels

def f (x : ℤ) : ℤ := x^6 - 7*x^5 + 21*x^4 - 35*x^3 + 35*x^2 - 21*x + 7

lemma shift (n : ℤ) : (n+1)*f (n+1) = n^7+1 := by
  unfold f
  ring

private lemma seven : Prime (7 : ℤ) := by
  rw [Int.prime_iff_natAbs_prime]
  decide

private lemma ramify {x : ℤ} (hx : 7 ∣ x) : ∃ a, f x = 7*(1+x*a) := by
  obtain ⟨t,ht⟩ := hx
  refine ⟨x^4*t-x^4+3*x^3-5*x^2+5*x-3, ?_⟩
  rw [ht]
  unfold f
  ring

private lemma cancel {x z : ℤ} (hx : ¬7 ∣ x) (k : ℕ)
    (h : x ∣ 7^k*z) : x ∣ z := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    rw [pow_succ',mul_assoc] at h
    obtain ⟨u,hu⟩ := h
    have hd : (7 : ℤ) ∣ x*u := ⟨_,hu.symm⟩
    obtain ⟨c,hc⟩ := (seven.dvd_or_dvd hd).resolve_left hx
    refine ⟨c, ?_⟩
    rw [hc] at hu
    linarith only [hu]

/-- After dividing by the cyclotomic power, the remaining quotient z
still has the factor x. The hypotheses are the evaluations of
R = (y + xi)(y + xj), P / f^k = xA + yB + (R / f)V, and x dividing P. -/
theorem extra_factor {x y q i j z A B V : ℤ} {k : ℕ}
    (hroot : x*f x ∣ y*f y)
    (hq : (y+x*i)*(y+x*j) = f x*q)
    (hz : z = x*A+y*B+q*V)
    (hp : x ∣ f x^k*z) : x ∣ z := by
  have hmod : (7 : ℤ) ≡ f x [ZMOD x] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨x^5-7*x^4+21*x^3-35*x^2+35*x-21, ?_⟩
    unfold f
    ring
  have hk := ((hmod.pow k).mul_right z).dvd_iff.mpr hp
  by_cases hx : (7 : ℤ) ∣ x
  · obtain ⟨a,ha⟩ := ramify hx
    have h7 : (7 : ℤ) ∣ y*f y := dvd_trans (dvd_mul_of_dvd_left hx _) hroot
    have hy : (7 : ℤ) ∣ y := by
      apply seven.dvd_of_dvd_pow (n := 7)
      obtain ⟨w,hw⟩ := h7
      refine ⟨w+y^6-3*y^5+5*y^4-5*y^3+3*y^2-y, ?_⟩
      unfold f at hw
      linear_combination hw
    obtain ⟨b,hb⟩ := ramify hy
    have hxy : x ∣ y*(1+y*b) := by
      apply (Int.mul_dvd_mul_iff_left (by decide : (7 : ℤ) ≠ 0)).mp
      obtain ⟨s,hs⟩ := hroot
      rw [ha,hb] at hs
      refine ⟨(1+x*a)*s, ?_⟩
      linear_combination hs
    have hq' : x ∣ (1+y*b)*q := by
      obtain ⟨u,hu⟩ := hxy
      obtain ⟨v,hv⟩ := dvd_add hy (dvd_mul_of_dvd_left hx j)
      have he : (y+x*i)*v = (1+x*a)*q := by
        rw [ha,hv] at hq
        linarith only [hq]
      refine ⟨(u+i*(1+y*b))*v-(1+y*b)*a*q, ?_⟩
      linear_combination v*hu - (1+y*b)*he
    have hv : x ∣ (1+y*b)*z := by
      obtain ⟨r,hr⟩ := hq'
      obtain ⟨s,hs⟩ := hxy
      refine ⟨(1+y*b)*A+s*B+r*V, ?_⟩
      rw [hz]
      linear_combination B*hs + V*hr
    have co : IsCoprime (7 : ℤ) (1+y*b) := by
      obtain ⟨t,ht⟩ := hy
      refine ⟨-t*b,1,?_⟩
      rw [ht]
      ring
    obtain ⟨r,s,he⟩ := (show IsCoprime ((7 : ℤ)^k) (1+y*b) from co.pow_left)
    have hm := dvd_add (dvd_mul_of_dvd_right hk r) (dvd_mul_of_dvd_right hv s)
    have heq : r * (7^k*z) + s * ((1+y*b)*z) = z := by
      linear_combination z*he
    rw [heq] at hm
    exact hm
  · exact cancel hx k hk

/-- Scalar exclusion used for each short row. -/
theorem small_row {x z : ℤ} {k : ℕ}
    (hf : 0 < f x) (hz : x ∣ z)
    (bound : |f x^k*z| < x*f x^k) : z = 0 := by
  have h : |z| < x := by
    rw [abs_mul,abs_of_pos (pow_pos hf k),mul_comm x] at bound
    exact lt_of_mul_lt_mul_left bound (pow_pos hf k).le
  by_contra he
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr he) (by simpa using hz : x ∣ |z|))

end TwoLabels

#print axioms TwoLabels.extra_factor
#print axioms TwoLabels.small_row
