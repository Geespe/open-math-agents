import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace A066023Polynomial
open Polynomial

/-- Reducing the polynomial divisibility modulo seven and lifting its quotient
expresses the value on the fiber over one as one modulo seven. -/
theorem lift_fiber_congruence (f g : ℤ[X]) (h : f ^ 7 - 1 ∣ g ^ 7 - 1) :
    ∃ q w : ℤ[X], g - 1 = (f - 1) * q + 7 * w := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let φ := Int.castRingHom (ZMod 7)
  have hpow : (f.map φ - 1) ^ 7 ∣ (g.map φ - 1) ^ 7 := by
    simpa [sub_pow_char, φ] using Polynomial.map_dvd φ h
  obtain ⟨q, hq⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 7 ≠ 0)).mp hpow
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (f := φ) ZMod.intCast_surjective q
  let rem := g - 1 - (f - 1) * Q
  have hr : rem.map φ = 0 := by simp [rem, hQ, hq]
  have hd : C (7 : ℤ) ∣ rem := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    simpa [φ] using congrArg (fun p : (ZMod 7)[X] => p.coeff i) hr
  obtain ⟨w, hw⟩ := hd
  refine ⟨Q, w, ?_⟩
  change g - 1 - (f - 1) * Q = C (7 : ℤ) * w at hw
  norm_num at hw
  linear_combination hw

/-- A seventh root of unity equal to one modulo seven in a domain in which
seven is a nonunit must be one. -/
theorem trivial_root {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (hn : ¬ IsUnit (7 : R)) {y w : R} (hy : y ^ 7 = 1) (hc : y = 1 + 7*w) :
    y = 1 := by
  subst y
  by_contra h
  have hw : w ≠ 0 := by rintro rfl; simp at h
  let v := 3*w+35*w^2+245*w^3+1029*w^4+2401*w^5+2401*w^6
  have hp : (49:R)*w*(1+7*v) = 0 := by
    dsimp [v]
    linear_combination hy
  have hz := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hw)
  apply hn
  apply isUnit_iff_dvd_one.mpr
  refine ⟨-v, ?_⟩
  linear_combination hz

/-- On every integral-domain fiber with seven a nonunit, a pair of integer
polynomials satisfying the divisibility has trivial seventh-root label over one. -/
theorem trivial_fiber {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (hn : ¬ IsUnit (7 : R)) (f g : ℤ[X]) (h : f^7 - 1 ∣ g^7 - 1)
    (t : R) (ht : aeval t f = 1) : aeval t g = 1 := by
  obtain ⟨q,w,hw⟩ := lift_fiber_congruence f g h
  obtain ⟨s,hs⟩ := h
  have hpow : (aeval t g)^7 - 1 = 0 := by
    simpa [ht] using congrArg (fun p : ℤ[X] => aeval t p) hs
  have hval : aeval t g - 1 = 7 * aeval t w := by
    simpa [ht, map_ofNat] using congrArg (fun p : ℤ[X] => aeval t p) hw
  exact trivial_root (w := aeval t w) hn (sub_eq_zero.mp hpow) (by linear_combination hval)



private theorem relPrime_of_map_one {F H : ℤ[X]}
    (hF : IsUnit F.leadingCoeff) (p : ℕ) [Fact p.Prime]
    (hH : H.map (Int.castRingHom (ZMod p)) = 1) : IsRelPrime F H := by
  intro a ha hb
  let φ := Int.castRingHom (ZMod p)
  have hc := isUnit_of_dvd_unit (leadingCoeff_dvd_leadingCoeff ha) hF
  have hd : a.map φ ∣ 1 := hH ▸ Polynomial.map_dvd φ hb
  have he := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
  rw [natDegree_map_eq_of_isUnit_leadingCoeff φ hc] at he
  have hconst := eq_C_of_natDegree_eq_zero he
  rw [hconst, leadingCoeff_C] at hc
  exact hconst ▸ isUnit_C.mpr hc

/-- An integer polynomial whose leading coefficient is a unit can be cancelled
from the seventh-power divisibility down to divisibility on the fiber over one. -/
theorem fiber_dvd (f g : ℤ[X]) (hm : IsUnit (f-1).leadingCoeff)
    (h : f^7 - 1 ∣ g^7 - 1) : f-1 ∣ g-1 := by
  have h1 : f-1 ∣ f^7-1 := by simpa using sub_dvd_pow_sub_pow f 1 7
  obtain ⟨q,w,hw⟩ := lift_fiber_congruence f g h
  have hv : f - 1 ∣ g - (1+7*w) := ⟨q, by linear_combination hw⟩
  have hs := hv.trans (sub_dvd_pow_sub_pow g (1+7*w) 7)
  have hd := dvd_sub (h1.trans h) hs
  let u := 3*w+35*w^2+245*w^3+1029*w^4+2401*w^5+2401*w^6
  have hx : f-1 ∣ 49 * (w * (1+7*u)) := by
    convert hd using 1
    dsimp [u]
    ring
  have h49 : IsRelPrime (f-1) 49 := by
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply relPrime_of_map_one hm 2
    rw [Polynomial.map_ofNat]
    simpa only [map_ofNat, map_one] using congrArg (C : ZMod 2 → (ZMod 2)[X]) (by decide : (49 : ZMod 2) = 1)
  have h7 : IsRelPrime (f-1) (1+7*u) := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply relPrime_of_map_one hm 7
    have hz : (7 : (ZMod 7)[X]) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 7 → (ZMod 7)[X]) (by decide : (7 : ZMod 7) = 0)
    simp [hz]
  have hw' : f-1 ∣ w := h7.dvd_of_dvd_mul_right (h49.dvd_of_dvd_mul_left hx)
  rw [hw]
  exact dvd_add (dvd_mul_right _ _) (hw'.mul_left 7)

/-- The fiber divisibility in the signs of A066023. The original
polynomial divisibility need only hold after passing to rational coefficients. -/
theorem plus_fiber_dvd (n m : ℤ[X]) (hn : n.Monic) (hdeg : 0 < n.natDegree)
    (h : (n.map (Int.castRingHom ℚ))^7+1 ∣ (m.map (Int.castRingHom ℚ))^7+1) :
    n+1 ∣ m+1 := by
  have hm : (n+1).Monic := hn.add_of_left (by simpa using natDegree_pos_iff_degree_pos.mp hdeg)
  have hm7 : (n^7+1).Monic := (hn.pow 7).add_of_left (by
    rw [degree_one]
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_pow]
    omega)
  have hd : n^7+1 ∣ m^7+1 :=
    (map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hm7).mp (by simpa using h)
  have hf : IsUnit ((-n)-1).leadingCoeff := by
    rw [show (-n)-1 = -(n+1) by ring, leadingCoeff_neg, hm.leadingCoeff]
    exact isUnit_one.neg
  have hs : (-n)^7-1 ∣ (-m)^7-1 := by
    rw [show (-n)^7-1 = -(n^7+1) by ring, show (-m)^7-1 = -(m^7+1) by ring]
    simpa only [neg_dvd, dvd_neg] using hd
  have hh := fiber_dvd (-n) (-m) hf hs
  rw [show -n-1 = -(n+1) by ring, show -m-1 = -(m+1) by ring] at hh
  simpa only [neg_dvd, dvd_neg] using hh

end A066023Polynomial





