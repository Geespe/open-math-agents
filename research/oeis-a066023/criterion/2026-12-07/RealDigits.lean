import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace A066023RealDigits

def F (n : ℤ) := n^6-n^5+n^4-n^3+n^2-n+1

def cubic {K : Type*} [CommRing K] (z : K) := z^3-z^2-2*z+1

/-- The seventh Newton sum for a monic cubic with elementary symmetric coefficients s,t,u. -/
def powSum {K : Type*} [CommRing K] (s t u : K) :=
  s^7-7*s^5*t+7*s^4*u+14*s^3*t^2-21*s^2*t*u-7*s*t^3+7*s*u^2+7*t^2*u

def normPoly {K : Type*} [CommRing K] (s t u : K) :=
  u^7-powSum t (s*u) (u^2)+powSum s t u-1

/-- The product of (a*z+b)^7-1 over the three roots of cubic. -/
def certificate {K : Type*} [CommRing K] (a b : K) :=
  normPoly (a+3*b) (-2*a^2+2*a*b+3*b^2) (-a^3-2*a^2*b+a*b^2+b^3)

private theorem norm_zero {K : Type*} [CommRing K] (s t u y : K)
    (h : u=y^3-s*y^2+t*y) (hy : y^7=1) : normPoly s t u=0 := by
  rw [h]
  let v := s-y
  let w := t-y*(s-y)
  calc
    _ = (y^7-1)*(w^7-(v^7-7*v^5*w+14*v^3*w^2-7*v*w^3)+1) := by
      unfold normPoly powSum v w
      ring
    _ = 0 := by rw [hy]; ring

theorem certificate_dvd (n m a b : ℤ) (hm : m=a*(n^2+1)+b*n)
    (hd : n^7+1 ∣ m^7+1) : F n ∣ certificate a b := by
  let k := (F n).natAbs
  let x : ZMod k := n
  let A : ZMod k := a
  let B : ZMod k := b
  let z := 1+x^2-x^3+x^4-x^5
  have hf : x^6-x^5+x^4-x^3+x^2-x+1=0 := by
    have h : ((F n : ℤ) : ZMod k)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simp [k])
    simpa [F,x] using h
  have hx : x^7 = -1 := by linear_combination (x+1)*hf
  have hz : x*z=x^2+1 := by dsimp [z]; linear_combination -hf
  have hh : x^3*cubic z = 0 := calc
    _ = (x*z)^3-x*(x*z)^2-2*x^2*(x*z)+x^3 := by unfold cubic; ring
    _ = 0 := by rw [hz]; linear_combination hf
  have hz' : cubic z=0 := calc
    _ = -(x^7)*cubic z := by rw [hx]; ring
    _ = -(x^4)*(x^3*cubic z) := by ring
    _ = 0 := by rw [hh]; ring
  obtain ⟨q,hq⟩ := hd
  have hd' : (m : ZMod k)^7+1 = (x^7+1)*(q : ZMod k) := by
    simpa [x] using congrArg (fun v : ℤ => (v : ZMod k)) hq
  have hm' : (m : ZMod k) = A*(x^2+1)+B*x := by simpa [A,B,x] using congrArg (fun v : ℤ => (v : ZMod k)) hm
  have hmx : (m : ZMod k) = x*(A*z+B) := by rw [hm', ← hz]; ring
  rw [hmx,mul_pow,hx] at hd'
  have hy : (A*z+B)^7=1 := by linear_combination -hd'
  have hcert : certificate A B = 0 := by
    apply norm_zero _ _ _ (A*z+B) _ hy
    unfold cubic at hz'
    linear_combination -A^3*hz'
  have h : ((certificate a b : ℤ) : ZMod k)=0 := by
    simpa [certificate,normPoly,powSum,A,B] using hcert
  simpa [k] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h

private theorem no_rational_root (q : ℚ) (h : cubic q=0) : False := by
  let p : Polynomial ℤ := Polynomial.X^3-Polynomial.X^2-Polynomial.C 2*Polynomial.X+1
  have mon : p.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 3
    · dsimp [p]; compute_degree
    · dsimp [p]; norm_num [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow,
        show (2 : Polynomial ℤ) = Polynomial.C 2 by norm_num,Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
  have htwo : (Polynomial.aeval q) (2 : Polynomial ℤ) = 2 := by
    rw [show (2 : Polynomial ℤ)=1+1 by ring,map_add,map_one]
    norm_num
  have heval : Polynomial.aeval q p = 0 := by simpa [p,cubic,htwo] using h
  obtain ⟨v,hq,hv⟩ := exists_integer_of_is_root_of_monic mon heval
  have hv1 : v ∣ (1 : ℤ) := by
    simpa [p,Polynomial.coeff_X_pow] using hv
  have hp : v=1 ∨ v= -1 := by
    have hv2 := Int.le_of_dvd (show (0:ℤ)<1 by decide) ((abs_dvd _ _).mpr hv1)
    have hv3 := abs_le.mp hv2
    have hv0 : v≠0 := by rintro rfl; norm_num at hv1
    omega
  rcases hp with hv|hv <;> rw [hq,hv] at h <;> norm_num [cubic] at h

private theorem nonzero_factor (a b : ℤ) (z : ℝ) (hz : cubic z = 0)
    (h : ¬ (a=0 ∧ b=1)) : ((a:ℝ)*z+b)^7-1 ≠ 0 := by
  intro hf
  have h1 : (a:ℝ)*z+b=1 := (show Odd 7 by decide).pow_injective (by simpa using sub_eq_zero.mp hf)
  by_cases ha : a=0
  · exact h ⟨ha, by rw [ha] at h1; exact_mod_cast (by simpa using h1 : (b:ℝ)=1)⟩
  let q : ℚ := (1-(b:ℚ))/a
  have hq : (q:ℝ)=z := by
    dsimp [q]
    push_cast
    apply (div_eq_iff (by exact_mod_cast ha)).mpr
    linarith
  apply no_rational_root q
  have hq' : cubic (q:ℝ)=0 := by rwa [hq]
  unfold cubic at hq' ⊢
  exact_mod_cast hq'

private theorem norm_product {K : Type*} [CommRing K] (p q r : K) :
    normPoly (p+q+r) (p*q+p*r+q*r) (p*q*r)=(p^7-1)*(q^7-1)*(r^7-1) := by
  unfold normPoly powSum
  ring

private theorem real_factorization (a b : ℤ) :
    ∃ r s t : ℝ, cubic r=0 ∧ cubic s=0 ∧ cubic t=0 ∧
      |r|≤2 ∧ |s|≤2 ∧ |t|≤2 ∧
      ((certificate a b : ℤ) : ℝ) =
      (((a:ℝ)*r+b)^7-1)*(((a:ℝ)*s+b)^7-1)*(((a:ℝ)*t+b)^7-1) := by
  have hc : Continuous (cubic (K:=ℝ)) := by unfold cubic; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (9/5:ℝ)≤181/100 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic (9/5:ℝ)) (cubic (181/100:ℝ)) by
      constructor <;> norm_num [cubic])
  let s := 2-r^2
  let t := r^2-r-1
  have hcs : cubic s=0 := by unfold cubic s; unfold cubic at he; linear_combination (-r^3-r^2+2*r+1)*he
  have hct : cubic t=0 := by unfold cubic t; unfold cubic at he; linear_combination (r^3-2*r^2-r+1)*he
  obtain ⟨hr0,hr1⟩ := hr
  have rsq0 : (9/5:ℝ)^2 ≤ r^2 := by gcongr
  have rsq1 : r^2 ≤ (181/100:ℝ)^2 := by gcongr
  refine ⟨r,s,t,he,hcs,hct,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩,
    abs_le.mpr ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩,?_⟩
  rw [← norm_product]
  have hrs : r+s+t=1 := by dsimp [s,t]; ring
  have hrst : r*s+r*t+s*t= -2 := by dsimp [s,t]; unfold cubic at he; linear_combination -r*he
  have hprod : r*s*t= -1 := by dsimp [s,t]; unfold cubic at he; linear_combination (-r^2+1)*he
  have hsum (a b : ℝ) : (a*r+b)+(a*s+b)+(a*t+b)=a+3*b := by linear_combination a*hrs
  have hpair (a b : ℝ) : (a*r+b)*(a*s+b)+(a*r+b)*(a*t+b)+(a*s+b)*(a*t+b)=
      -2*a^2+2*a*b+3*b^2 := by linear_combination a^2*hrst + 2*a*b*hrs
  have hall (a b : ℝ) : (a*r+b)*(a*s+b)*(a*t+b)= -a^3-2*a^2*b+a*b^2+b^3 := by
    linear_combination a^3*hprod + a^2*b*hrst + a*b^2*hrs
  rw [hsum,hpair,hall]
  simp [certificate,normPoly,powSum]

theorem reciprocal_digit_bound (n m a b : ℤ) (hn : n<m)
    (hm : m=a*(n^2+1)+b*n) (hd : n^7+1 ∣ m^7+1) :
    F n ≤ ((2*|a|+|b|)^7+1)^3 := by
  obtain ⟨r,s,t,hr,hs,ht,br,bs,bt,hfac⟩ := real_factorization a b
  have h : ¬ (a=0 ∧ b=1) := by rintro ⟨rfl,rfl⟩; simp_all
  have hnz := mul_ne_zero (mul_ne_zero (nonzero_factor a b r hr h) (nonzero_factor a b s hs h))
    (nonzero_factor a b t ht h)
  have hne : certificate a b ≠ 0 := by
    intro hbad
    rw [hbad] at hfac
    exact hnz (by simpa using hfac.symm)
  have dvd := (dvd_abs _ _).mpr (certificate_dvd n m a b hm hd)
  have lower := Int.le_of_dvd (abs_pos.mpr hne) dvd
  let L : ℝ := 2*|(a:ℝ)|+|(b:ℝ)|
  have bound {z : ℝ} (h : |z|≤2) : |((a:ℝ)*z+b)^7-1| ≤ L^7+1 := by
    have h0 : |(a:ℝ)*z+b| ≤ L := calc
      _ ≤ |(a:ℝ)| * |z|+|(b:ℝ)| := by simpa using abs_add_le ((a:ℝ)*z) b
      _ ≤ L := by dsimp [L]; rw [mul_comm 2]; exact add_le_add_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) _
    calc
      _ ≤ |((a:ℝ)*z+b)^7|+|(-1:ℝ)| := by rw [sub_eq_add_neg]; exact abs_add_le _ _
      _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg _) h0 7
  have hu : |((certificate a b : ℤ) : ℝ)| ≤ (L^7+1)^3 := by
    rw [hfac,abs_mul,abs_mul,show (L^7+1)^3 = ((L^7+1)*(L^7+1))*(L^7+1) by ring]
    exact mul_le_mul (mul_le_mul (bound br) (bound bs) (abs_nonneg _) ((abs_nonneg _).trans (bound br))) (bound bt) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (bound br)) ((abs_nonneg _).trans (bound br)))
  apply lower.trans
  dsimp [L] at hu
  exact_mod_cast hu
end A066023RealDigits
