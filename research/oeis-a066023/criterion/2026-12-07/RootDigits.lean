import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Polynomial

namespace A066023Digits

/-- An order-seven polynomial residue of degree at most six is a group monomial. -/
theorem torsion_monomial (p : ℚ[X]) (hp : p.natDegree < 7)
    (h : X ^ 7 - 1 ∣ p ^ 7 - 1) : ∃ i < 7, p = X ^ i := by
  obtain ⟨q, hq⟩ := h
  let z := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hz : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have ev : (aeval z p) ^ 7 = 1 := by
    have e := congrArg (aeval z) hq
    simpa [hz.pow_eq_one, sub_eq_zero] using e
  obtain ⟨i, hi, hzi⟩ := hz.eq_pow_of_pow_eq_one ev
  refine ⟨i, hi, ?_⟩
  have h1 : p.eval 1 = 1 := by
    have e := congrArg (eval (1 : ℚ)) hq
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, one_pow, sub_self,
      zero_mul, sub_eq_zero] at e
    exact (show Odd 7 by decide).pow_injective (by simpa using e)
  have fac : X - C (1 : ℚ) ∣ p - X ^ i := dvd_iff_isRoot.mpr (by simp [IsRoot, h1])
  obtain ⟨v, hv⟩ := fac
  by_contra hne
  have v0 : v ≠ 0 := by
    intro hv0
    apply hne
    simpa [hv0, sub_eq_zero] using hv
  have e := congrArg (aeval z) hv
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one, ← hzi, sub_self] at e
  have vz : aeval z v = 0 := (mul_eq_zero.mp e.symm).resolve_left
    (sub_ne_zero.mpr (hz.ne_one (by decide)))
  have six := natDegree_le_of_dvd (minpoly.dvd ℚ z vz) v0
  rw [← cyclotomic_eq_minpoly_rat hz (by decide), natDegree_cyclotomic] at six
  have deg := natDegree_sub_le (p := p) (q := X ^ i)
  rw [hv, natDegree_mul (X_sub_C_ne_zero _) v0, natDegree_X_sub_C] at deg
  simp only [natDegree_pow, natDegree_X, mul_one] at deg
  norm_num [Nat.totient_prime (by decide : Nat.Prime 7)] at six
  omega

/-- At base -n, digits of absolute value < n cannot represent zero nontrivially. -/
private theorem small_digits (n : ℤ) (hn : 1 < n) (k : ℕ) (p : ℤ[X])
    (hk : p.natDegree < k ∨ p = 0) (hc : ∀ i, |p.coeff i| < n) :
    |p.eval (-n)| ≤ n ^ k - 1 ∧ (p.eval (-n) = 0 → p = 0) := by
  induction k generalizing p with
  | zero =>
    have h : p = 0 := hk.resolve_left (by omega)
    simp [h]
  | succ k ih =>
    by_cases hp : p.divX = 0
    · have h := p.divX_mul_X_add
      simp only [hp, zero_mul, zero_add] at h
      have hn1 : n ≤ n ^ (k+1) := by
        simpa using (pow_le_pow_right₀ (show 1 ≤ n by omega) (show 1 ≤ k+1 by omega))
      rw [← h, eval_C]
      constructor
      · have := hc 0
        omega
      · intro h0
        simp [h0]
    have hk' : p.divX.natDegree < k ∨ p.divX = 0 := by
      left
      have pd : p.natDegree ≠ 0 := by
        intro he
        apply hp
        rw [eq_C_of_natDegree_eq_zero he, divX_C]
      rw [natDegree_divX_eq_natDegree_tsub_one]
      rcases hk with hk | rfl
      · omega
      · simp at pd
    obtain ⟨b, u⟩ := ih p.divX hk' (fun i => by simpa [coeff_divX] using hc (i+1))
    have identity := congrArg (eval (-n)) p.divX_mul_X_add
    simp only [eval_add, eval_mul, eval_X, eval_C] at identity
    have ac := hc 0
    constructor
    · rw [← identity]
      have hb := abs_add_le (p.divX.eval (-n) * -n) (p.coeff 0)
      rw [abs_mul, abs_neg, abs_of_pos (show 0<n by omega)] at hb
      rw [pow_succ]
      nlinarith only [hb, mul_le_mul_of_nonneg_right b (show 0 ≤ n by omega),
        show |p.coeff 0| ≤ n-1 by omega]
    · intro h0
      have e : p.coeff 0 = p.divX.eval (-n) * n := by linarith
      by_cases hu : p.divX.eval (-n) = 0
      · exact (hp (u hu)).elim
      · have hpos : 1 ≤ |p.divX.eval (-n)| := by
          have := abs_pos.mpr hu
          omega
        rw [e, abs_mul, abs_of_pos (show 0<n by omega)] at ac
        nlinarith only [ac,mul_le_mul_of_nonneg_right hpos (show 0≤n by omega)]

/-- Test the seven coefficients after cyclically folding the seventh power.
If they all fit strictly between -n and n, an interior root is impossible. -/
theorem excludes (n m : ℤ) (p : ℤ[X]) (hn : 1 < n) (lo : n < m) (hi : m < n^3)
    (deg : p.natDegree < 7) (hm : p.eval (-n) = -m)
    (hc : ∀ i, |((p^7-1) %ₘ (X^7-1)).coeff i| < n) : ¬ n^7+1 ∣ m^7+1 := by
  intro hd
  let f : ℤ[X] := X^7-1
  let r := (p^7-1) %ₘ f
  have fm : f.Monic := monic_X_pow_sub_C 1 (by decide : 7 ≠ 0)
  have f1 : f ≠ 1 := by
    intro e
    have h := congrArg (eval (0 : ℤ)) e
    norm_num [f] at h
  have fd : f.natDegree = 7 := natDegree_X_pow_sub_C (r := (1 : ℤ)) 
  have dr := natDegree_modByMonic_lt (p^7-1) fm f1
  rw [fd] at dr
  obtain ⟨b,u⟩ := small_digits n hn 7 r (Or.inl dr) hc
  have he := congrArg (eval (-n)) (modByMonic_add_div (p^7-1) f)
  rw [eval_add,eval_mul] at he
  change r.eval (-n) + f.eval (-n) * _ = _ at he
  simp only [eval_sub,eval_pow,eval_X,eval_one,hm,f] at he
  obtain ⟨s,hs⟩ := hd
  have rd : n^7+1 ∣ r.eval (-n) := by
    refine ⟨(((p^7-1) /ₘ f).eval (-n)) - s,?_⟩
    linear_combination he - hs
  have rn : r.eval (-n) = 0 := by
    by_contra h
    have a := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr rd)
    omega
  have zero := (modByMonic_eq_zero_iff_dvd fm).mp (u rn)
  obtain ⟨q,hq⟩ := zero
  let hmap := Polynomial.map (Int.castRingHom ℚ)
  have td : (X^7-1 : ℚ[X]) ∣ (hmap p)^7-1 := by
    refine ⟨hmap q,?_⟩
    simpa [hmap,f] using congrArg hmap hq
  obtain ⟨i,hi7,hx⟩ := torsion_monomial (hmap p) ((natDegree_map_le).trans_lt deg) td
  have eq : p = X^i := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa [hmap] using hx
  rw [eq,eval_pow,eval_X] at hm
  have n0 : 0 < n := by omega
  have h35 : n^3 ≤ n^5 := pow_le_pow_right₀ (by omega) (by decide)
  interval_cases i <;> norm_num at hm <;> first | omega | nlinarith [sq_nonneg n, pow_nonneg n0.le 4, pow_nonneg n0.le 6]

end A066023Digits
