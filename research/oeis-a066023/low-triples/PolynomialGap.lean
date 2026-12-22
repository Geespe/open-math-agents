import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
A degree bound for polynomial families in A066023.
This is a theorem about polynomials, not a proof of the integer conjecture.
-/

namespace A066023
open Polynomial

theorem differential_identity {R : Type*} [CommRing R] (x y z a b c : R)
    (h : y^7-1 = (x^7-1)*z)
    (dh : 7*y^6*b = 7*x^6*a*z + (x^7-1)*c) :
    7*(x*(x^7-1)*b - y*(y^7-1)*a) =
      (x^7-1)^2 * (7*y*z*a + x*y*c - 7*x*z*b) := by
  linear_combination x*y*(x^7-1)*dh - (7*x*b*(x^7-1)+7*y*a)*h

theorem differential_square (x y : ℚ[X]) (h : x^7-1 ∣ y^7-1) :
    (x^7-1)^2 ∣ x*(x^7-1)*derivative y - y*(y^7-1)*derivative x := by
  obtain ⟨z, hz⟩ := h
  have hd : 7*y^6*derivative y = 7*x^6*derivative x*z + (x^7-1)*derivative z := by
    have e := congrArg derivative hz
    norm_num [derivative_mul, derivative_pow] at e
    exact e
  have e := differential_identity x y z (derivative x) (derivative y) (derivative z) hz hd
  refine ⟨C (1/7 : ℚ) * (7*y*z*derivative x + x*y*derivative z - 7*x*z*derivative y), ?_⟩
  apply mul_left_cancel₀ (show (7 : ℚ[X]) ≠ 0 by norm_num)
  rw [e]
  have eq : (7 : ℚ[X]) * C (1/7 : ℚ) = 1 := by
    rw [← map_ofNat C 7, ← map_mul]
    norm_num
  linear_combination -(x^7-1)^2 * (7*y*z*derivative x + x*y*derivative z - 7*x*z*derivative y) * eq

lemma degree_seven (p : ℚ[X]) :
    (p^7-1).natDegree = 7 * p.natDegree := by
  rw [← map_one (C : ℚ →+* ℚ[X]), natDegree_sub_C, natDegree_pow]

lemma positive_degree_nonzero {p : ℚ[X]} (hp : 0 < p.natDegree) : p ≠ 0 := by
  rintro rfl
  simp at hp

lemma summand_degree {x y : ℚ[X]} (hx : 0 < x.natDegree) (hy : 0 < y.natDegree) :
    (x*(x^7-1)*derivative y).natDegree = 8*x.natDegree + y.natDegree - 1 := by
  have h₁ := positive_degree_nonzero hx
  have h₂ := positive_degree_nonzero (p := x^7-1) (by rw [degree_seven]; omega)
  have h₃ : derivative y ≠ 0 := by
    intro h
    have t := eq_C_of_derivative_eq_zero h
    have l := congrArg natDegree t
    rw [natDegree_C] at l
    omega
  rw [natDegree_mul (mul_ne_zero h₁ h₂) h₃, natDegree_mul h₁ h₂,
    degree_seven, natDegree_derivative]
  omega

theorem polynomial_gap {x y : ℚ[X]} (hx : 0 < x.natDegree)
    (hy : x.natDegree < y.natDegree) (h : x^7-1 ∣ y^7-1) :
    13*x.natDegree < 8*y.natDegree := by
  have hp : 0 < y.natDegree := by omega
  have e₁ := summand_degree hx hp
  have e₂ := summand_degree hp hx
  have lt : (x*(x^7-1)*derivative y).natDegree < (y*(y^7-1)*derivative x).natDegree := by
    omega
  have e := natDegree_sub_eq_right_of_natDegree_lt lt
  have nz := positive_degree_nonzero (lt_of_le_of_lt (Nat.zero_le _) (lt.trans_eq e.symm))
  have le := natDegree_le_of_dvd (differential_square x y h) nz
  rw [natDegree_pow, degree_seven, e] at le
  omega

end A066023

#print axioms A066023.polynomial_gap

