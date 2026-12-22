import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two necessary conditions for the residual cubic of OEIS A066023

This file concerns the first subproblem of oeis-a066023.R1.H1.R2.
The theorem `cubic_residues` uses Jacobi reciprocity. The theorems
`lift_cubic` and `complement_bound` give a third-order congruence and
the inequality n+1 < 284*c^3. The higher-degree polynomial certificates
are checked separately in check_cubic.py.

The preliminary lemmas divisor_residue, lift_linear, and estimate are
from Geespe's LowTriples.lean in the earlier research branch.
-/

open scoped NumberTheorySymbols
namespace A066023.Reciprocity

def Phi (x : ℤ) : ℤ := x^6-x^5+x^4-x^3+x^2-x+1

/-- Every divisor of the part of Phi away from seven is one modulo seven. -/
theorem divisor_residue {n : ℤ} {q : ℕ}
    (hq : (q:ℤ) ∣ Phi n) (h7 : ¬ 7 ∣ q) (b : ℕ) (hb : b ∣ q) :
    b % 7 = 1 := by
  have res : ∀ a : ℕ, a ∣ q → a ≡ 1 [MOD 7] := by
    intro a
    induction a using Nat.recOnMul with
    | zero => intro h; exact False.elim (h7 (dvd_trans (dvd_zero 7) h))
    | one => intro _; exact Nat.ModEq.refl _
    | prime p hp =>
      intro h
      have hp7 : p ≠ 7 := by rintro rfl; exact h7 h
      have hd : (p:ℤ) ∣ Phi n := dvd_trans (Int.ofNat_dvd.mpr h) hq
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      unfold Phi at hz
      push_cast at hz
      let : Fact p.Prime := ⟨hp⟩
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hu : (-(n : ZMod p))^7 = 1 := by
        linear_combination -((n : ZMod p)+1)*hz
      have he : -(n : ZMod p) ≠ 1 := by
        intro e
        have e' : (n : ZMod p) = -1 := by linear_combination -e
        rw [e'] at hz
        have hh : (7 : ZMod p) = 0 := by linear_combination hz
        have hpd := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using hh)
        exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hpd).elim hp.ne_one hp7
      have hnz : -(n : ZMod p) ≠ 0 := by
        intro e
        rw [e] at hu
        simp at hu
      have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
      rw [orderOf_eq_prime hu he] at ho
      exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr ho).symm
    | mul a b ha hb' =>
      intro h
      have ea := ha (dvd_trans (dvd_mul_right _ _) h)
      have eb := hb' (dvd_trans (dvd_mul_left _ _) h)
      simpa only [one_mul] using ea.mul eb
  exact res b hb

/-- The part of t coming from 6 is exactly 3. -/
private lemma split_t {n t : ℤ} (hn : 1 < n) (ht : 1 < t) (hres : t % 7 = 3)
    (he : 7 * (t * (t-1) * (t+n-1)) = 6 * Phi n) :
    ∃ a : ℕ, t = 3 * (a : ℤ) ∧ a % 2 = 1 := by
  have hphi : 0 < Phi n := by
    have e : (n+1) * Phi n = n^7+1 := by unfold Phi; ring
    exact pos_of_mul_pos_right (e.symm ▸ (by positivity : 0 < n^7+1)) (by positivity)
  have dt : t.toNat ∣ 6 * (Phi n).toNat := by
    apply Int.ofNat_dvd.mp
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ t), Int.toNat_of_nonneg hphi.le, ← he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨d, a, hd, ha, hda⟩ := Nat.dvd_mul.mp dt
  have hdz : t = (d:ℤ) * a := by
    rw [← Nat.cast_mul, hda, Int.toNat_of_nonneg (by omega : 0 ≤ t)]
  have da : (a:ℤ) ∣ Phi n := by
    have e := Int.ofNat_dvd.mpr ha
    rwa [Int.toNat_of_nonneg hphi.le] at e
  have ha7 : ¬ 7 ∣ a := by
    intro h
    have : 7 ∣ t.toNat := by rw [← hda]; exact dvd_mul_of_dvd_right h d
    omega
  have ar := divisor_residue da ha7 a (dvd_refl a)
  have h6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd
  have h3 : d = 3 := by
    have h : t.toNat % 7 = d := by
      rw [← hda, Nat.mul_mod, ar, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  subst d
  have fa : (Phi n) % 2 = 1 := by
    have fac : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1 = 1 := by decide
    have h : ((Phi n - 1 : ℤ) : ZMod 2) = 0 := by
      unfold Phi
      push_cast
      rw [fac, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    omega
  have ha2 : ¬ 2 ∣ a := by
    intro h
    have := dvd_trans h ha
    omega
  exact ⟨a, by norm_num at hdz; exact hdz, by omega⟩

/-- The parity computation after taking out the small factors. -/
private lemma mod_four {n b : ℕ}
    (he : 7 * (2*(b:ℤ)+1)*b*(2*b+(n:ℤ)) = 3 * Phi n) :
    b % 4 = 1 ∧ n % 2 = 1 := by
  have test : ∀ x y : ZMod 4, 7*(2*y+1)*y*(2*y+x) =
      3*(x^6-x^5+x^4-x^3+x^2-x+1) → y = 1 ∧ (x = 1 ∨ x = 3) := by decide
  have e := congrArg (fun z : ℤ => (z : ZMod 4)) he
  unfold Phi at e
  push_cast at e
  obtain ⟨hb, hn⟩ := test n b e
  have eb : (b : ZMod 4) = ((1 : ℕ) : ZMod 4) := by simpa using hb
  have b1 := (ZMod.natCast_eq_natCast_iff b 1 4).mp eb
  change b % 4 = 1 % 4 at b1
  refine ⟨by omega, ?_⟩
  rcases hn with hn | hn
  · have h := (ZMod.natCast_eq_natCast_iff n 1 4).mp (by simpa using hn)
    change n % 4 = 1 % 4 at h
    omega
  · have h := (ZMod.natCast_eq_natCast_iff n 3 4).mp (by simpa using hn)
    change n % 4 = 3 % 4 at h
    omega

/-- The seventh power relation suffices even for composite d. -/
private lemma symbol_one {n : ℤ} {d : ℕ} (hd : (d:ℤ) ∣ Phi n) :
    J(-n | d) = 1 := by
  have hh : (d:ℤ) ∣ 1 - (-n)^7 := by
    rw [show 1 - (-n)^7 = (n+1)*Phi n by unfold Phi; ring]
    exact dvd_mul_of_dvd_right hd _
  have eq : (-n)^7 ≡ 1 [ZMOD (d:ℤ)] := Int.modEq_iff_dvd.mpr hh
  have h : J((-n)^7 | d) = 1 :=
    (jacobiSym.mod_left' eq).trans (jacobiSym.one_left d)
  rw [jacobiSym.pow_left] at h
  rcases jacobiSym.trichotomy (-n) d with u|u|u
  · rw [u] at h
    norm_num at h
  · exact u
  · rw [u] at h
    norm_num at h

/-- A reciprocity constraint on two divisors b and c with c = 2b + n. -/
theorem jacobi_pair {n b c : ℕ} (hb : b % 4 = 1) (hc : Odd c) (he : c = 2*b+n)
    (db : (b:ℤ) ∣ Phi n) (dc : (c:ℤ) ∣ Phi n) :
    c % 8 = 1 ∨ c % 8 = 7 := by
  have hb' : Odd b := Nat.odd_iff.mpr (by omega)
  have mb : -(n:ℤ) ≡ -(c:ℤ) [ZMOD (b:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-2, by omega⟩
  have mc : -(n:ℤ) ≡ 2 * (b:ℤ) [ZMOD (c:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨1, by omega⟩
  have jm : J(-1 | b) = 1 := by
    rw [jacobiSym.mod_right (-1) hb']
    change J(-1 | b % 4) = 1
    rw [hb, jacobiSym.one_right]
  have h1 := symbol_one db
  rw [jacobiSym.mod_left' mb, ← neg_one_mul (c:ℤ), jacobiSym.mul_left, jm,
      one_mul, ← jacobiSym.quadratic_reciprocity_one_mod_four hb hc] at h1
  have h2 := symbol_one dc
  rw [jacobiSym.mod_left' mc, jacobiSym.mul_left, h1, mul_one,
      jacobiSym.mod_right 2 hc] at h2
  change J(2 | c % 8) = 1 at h2
  have oddc := Nat.odd_iff.mp hc
  have r : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
  rcases r with e|e|e|e
  · exact .inl e
  · rw [e] at h2
    norm_num at h2
  · rw [e] at h2
    norm_num at h2
  · exact .inr e

/-- Necessary congruences for the first residual case of the reduction.
The equations and congruences are over the integers, as in the PR. -/
theorem cubic_residues {n t : ℤ} (hn : 1 < n) (ht : 1 < t)
    (h7 : 7 ∣ n+1) (hres : t % 7 = 3)
    (he : 7 * (t * (t-1) * (t+n-1)) = 6 * Phi n) :
    t % 8 = 3 ∧ (n % 56 = 13 ∨ n % 56 = 55) := by
  obtain ⟨a, ha, ao⟩ := split_t hn ht hres he
  let b : ℕ := ((t-1)/2).toNat
  let k : ℕ := n.toNat
  let c := 2*b+k
  have ek : (k:ℤ) = n := by unfold k; omega
  have eb : t = 2*(b:ℤ)+1 := by unfold b; omega
  have ec : (c:ℤ) = t+n-1 := by unfold c; omega
  have eq : 7 * (2*(b:ℤ)+1)*b*(2*b+(k:ℤ)) = 3 * Phi k := by
    rw [ek, ← eb, show 2*(b:ℤ)+n = t+n-1 by omega]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination he - 7*t*(t+n-1)*eb
  have hp : Phi k = 7*(a:ℤ)*b*c := by
    rw [← eb, ← show (c:ℤ) = 2*b+(k:ℤ) by unfold c; push_cast; try rfl, ha] at eq
    linarith only [eq]
  have db : (b:ℤ) ∣ Phi k := by rw [hp]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dc : (c:ℤ) ∣ Phi k := by rw [hp]; exact dvd_mul_left _ _
  obtain ⟨bm, ko⟩ := mod_four eq
  have co : Odd c := Nat.odd_iff.mpr (by unfold c; omega)
  have cm := jacobi_pair bm co rfl db dc
  unfold c at cm
  omega

theorem lift_linear {n t a : ℤ} (h7 : 7 ∣ n+1)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n)
    (ha : a ∣ n+1) (ht : a ∣ t-3) :
    a^2 ∣ 11*(t-3)+24*(n+1) := by
  obtain ⟨w,hw⟩ := h7
  obtain ⟨v,hv⟩ := ha
  obtain ⟨r,hr⟩ := ht
  let P := 6*(n+1)^3*w-6*(n+1)^3+18*(n+1)^2-30*(n+1)+30
  have H : 11*(t-3)+24*(n+1) =
      (n+1)^2*P-5*(t-3)*(n+1)-(t-3)^2*(n+t+4) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    unfold P
    unfold Phi at he
    linear_combination he + 6*(n+1)^5*hw
  refine ⟨v^2*P-5*r*v-r^2*(n+t+4), ?_⟩
  rw [H, hv, hr]
  ring

lemma estimate {n t : ℤ} (hn : 10 ≤ n) (ht : 1 < t)
    (hu : t+n ≤ n^2) (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n) :
    10*(n+1)^2 < 11*(t-3)+24*(n+1) ∧ 11*(t-3)+24*(n+1) < 11*(n+1)^2 := by
  refine ⟨?_, by linarith⟩
  let U := 10*n^2-4*n+19
  have gap : 7*U*(U-11)*(U+11*(n-1)) < 6*11^3*Phi n := by
    have h0 : 0 ≤ n-10 := by omega
    have h : 0 < 986*(n-10)^6+51874*(n-10)^5+1100986*(n-10)^4+
        11875480*(n-10)^3+66499422*(n-10)^2+169179054*(n-10)+108867814 := by
      positivity
    unfold U Phi
    linarith only [h]
  by_contra! h
  have le : 11*t ≤ U := by unfold U; linarith
  have h1 : 7*(11*t)*(11*(t-1))*(11*(t+n-1)) ≤ 7*U*(U-11)*(U+11*(n-1)) := by
    have pU : 0 < U := by linarith
    have pV : 0 < U-11 := by linarith
    have pW : 0 < t+n-1 := by linarith
    gcongr <;> linarith
  linarith only [gap,h1,he]

/-- The second-order expansion gives one more factor of the common divisor. -/
theorem lift_cubic {n t a : ℤ} (h7 : 7 ∣ n+1)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n)
    (ha : a ∣ n+1) (ht : a ∣ t-3) :
    a^3 ∣ 1494*(n+1)^2-121*(11*(t-3)+24*(n+1)) := by
  obtain ⟨j,hj⟩ := lift_linear h7 he ha ht
  obtain ⟨w,hw⟩ := h7
  obtain ⟨v,hv⟩ := ha
  obtain ⟨r,hr⟩ := ht
  let P := 6*(n+1)^2*w-6*(n+1)^2+18*(n+1)-30
  have H : 1494*(n+1)^2-121*(11*(t-3)+24*(n+1)) =
      (11*(t-3)+24*(n+1))*(66*(t-3)-89*(n+1))
        +121*((t-3)^2*((n+1)+(t-3))-(n+1)^3*P) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    unfold P
    unfold Phi at he
    linear_combination -121*he - 726*(n+1)^5*hw
  refine ⟨j*(66*r-89*v)+121*(r^2*(v+r)-v^3*P), ?_⟩
  rw [H,hj,hv,hr]
  ring

/-- The bound applies to every common divisor a with n+1 = a*c.
Taking a = gcd(n+1,t-3) gives the strongest version. -/
theorem complement_bound {n t a c : ℤ} (hn : 10 ≤ n) (ht : 1 < t)
    (hu : t+n ≤ n^2) (h7 : 7 ∣ n+1)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n)
    (ha : 0 < a) (hac : n+1 = a*c) (hd : a ∣ t-3) :
    n+1 < 284*c^3 := by
  have dvd := lift_cubic h7 he (show a ∣ n+1 from ⟨c,hac⟩) hd
  obtain ⟨hl,hr⟩ := estimate hn ht hu he
  have hp : 0 < (n+1)^2 := by positivity
  have hpos : 0 < 1494*(n+1)^2-121*(11*(t-3)+24*(n+1)) := by
    linarith only [hr,hp]
  have hlt : a^3 < 284*(n+1)^2 := by
    linarith only [Int.le_of_dvd hpos dvd,hl]
  have cp : 0 < c := pos_of_mul_pos_right (hac ▸ (by omega : 0 < n+1)) ha.le
  have al : a < 284*c^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    rw [hac] at hlt
    linarith only [hlt]
  rw [hac]
  linarith only [mul_lt_mul_of_pos_right al cp]

end A066023.Reciprocity

#print axioms A066023.Reciprocity.cubic_residues
#print axioms A066023.Reciprocity.lift_cubic
#print axioms A066023.Reciprocity.complement_bound


