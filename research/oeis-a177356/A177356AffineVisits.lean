import OMAStatements.S_oeis_a177356

/-! Affine visits for the running-modulus recurrence.

The ordinary quotient code of a block is read from most to least significant
digit. The slope numerator and intercept below are integers, both scaled
by the same denominator q. -/

namespace RumorAffine

open OMA.S_oeis_a177356 (rumorSeq)

def code (b : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b * code b d k + d k

theorem code_lt (b : ℕ) (d : ℕ → ℕ) (hd : ∀ k, d k < b) (k : ℕ) :
    code b d k < b^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    have h := Nat.mul_le_mul_left b (show code b d k + 1 ≤ b^k by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [code, pow_succ']
    have := hd k
    omega

theorem code_append (b : ℕ) (d : ℕ → ℕ) (s k : ℕ) :
    code b d (s+k) = b^k * code b d s + code b (fun j => d (s+j)) k := by
  induction k with
  | zero => simp [code]
  | succ k ih => rw [← Nat.add_assoc, code, ih, code, pow_succ']; ring

private theorem within (b q : ℕ) (d : ℕ → ℕ) (v : ℕ → ℤ) (r : ℕ)
    (hb : 1 < b) (hq : 0 < q) (hd : ∀ k, d k < b)
    (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k)
    (last : 0 ≤ v r ∧ v r ≤ q) : ∀ k ≤ r, 0 ≤ v k ∧ v k ≤ q := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact last
  | of_succ k h ih =>
    rw [step] at ih
    have hq' : 0 < (q:ℤ) := by omega
    have hb' : 0 < (b:ℤ) := by omega
    have h₁ := mul_nonneg hq'.le (Int.natCast_nonneg (d k))
    have h₂ := mul_le_mul_of_nonneg_left (show (d k:ℤ) ≤ (b:ℤ)-1 by have := hd k; omega) hq'.le
    constructor
    · exact nonneg_of_mul_nonneg_right (by omega : 0 ≤ (b:ℤ)*v k) hb'
    · apply le_of_mul_le_mul_left _ hb'
      linarith

private theorem slope_mod (b a q : ℕ) (v : ℕ → ℤ) (d : ℕ → ℕ)
    (v0 : v 0 = a) (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k) (k : ℕ) :
    v k = (b:ℤ)^k*a - (q:ℤ)*code b d k := by
  induction k with
  | zero => simp [code, v0]
  | succ k ih =>
    rw [step, ih, code, pow_succ']
    push_cast
    ring

private theorem slopes_repeat (b a q r : ℕ) (v : ℕ → ℤ) (d : ℕ → ℕ)
    (hb : 1 < b) (hq : 0 < q) (ha : a ≤ q) (hd : ∀ k, d k < b)
    (v0 : v 0 = a) (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k)
    (loop : v r = a) (s : ℕ) (_hs : s ≤ r) (vs : v s = a) :
    ∀ k, k+s ≤ r → v (k+s) = v k := by
  have bound := within b q d v r hb hq hd step (by omega)
  have back (k : ℕ) (hk : k < r) :
      (v k = 0 → v (k+1) = 0) ∧ (v k = q → v (k+1) = q) := by
    have hn := bound (k+1) (by omega)
    rw [step] at hn ⊢
    have hlow := mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg (d k))
    have hhigh := mul_le_mul_of_nonneg_left (show (d k:ℤ) ≤ (b:ℤ)-1 by have := hd k; omega)
      (Int.natCast_nonneg q)
    constructor <;> intro h <;> rw [h] at hn ⊢ <;> linarith
  have ends (k : ℕ) (hk : k ≤ r) :
      (v k = 0 → a = 0) ∧ (v k = q → a = q) := by
    induction hk using Nat.decreasingInduction with
    | self => omega
    | of_succ k h ih => exact ⟨ih.1 ∘ (back k h).1, ih.2 ∘ (back k h).2⟩
  intro k
  induction k with
  | zero => simp [vs,v0]
  | succ k ih =>
    intro hk
    rw [Nat.succ_add] at hk ⊢
    change v (k+s+1) = v (k+1)
    have h := ih (by omega)
    have h₁ := bound (k+s+1) hk
    have h₂ := bound (k+1) (by omega)
    have h₃ := ends (k+s+1) hk
    have h₄ := ends (k+1) (by omega)
    have rel : v (k+s+1)-v (k+1) = (q:ℤ)*((d k:ℤ)-d (k+s)) := by
      rw [step,step,h]
      ring
    rcases lt_trichotomy (d k) (d (k+s)) with lt | eq | gt
    · have := mul_le_mul_of_nonneg_left (show (d k:ℤ)-d (k+s) ≤ -1 by omega)
        (Int.natCast_nonneg q)
      rw [mul_neg_one] at this
      omega
    · rw [eq, sub_self, mul_zero] at rel
      exact sub_eq_zero.mp rel
    · have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (d k:ℤ)-d (k+s) by omega)
        (Int.natCast_nonneg q)
      rw [mul_one] at this
      omega

private theorem early_return (b a q r s : ℕ) (v : ℕ → ℤ) (d : ℕ → ℕ)
    (hb : 1 < b) (hq : 1 < q) (ha : a ≤ q) (cop : a.Coprime q)
    (hd : ∀ k, d k < b) (v0 : v 0 = a)
    (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k)
    (loop : v r = a) (hs : 0 < s) (hsr : s ≤ r) (vs : v s = a) :
    ∃ j : ℕ, 0 < j ∧ j ≤ s ∧ j < q ∧ v j = a := by
  by_cases h : s < q
  · exact ⟨s,hs,le_rfl,h,vs⟩
  have hr : 0 < r := by omega
  have hpow : 1 < b^r := one_lt_pow₀ hb hr.ne'
  have hr' := slope_mod b a q v d v0 step r
  have dv : q ∣ b^r-1 := by
    have d' : (q:ℤ) ∣ ((b:ℤ)^r-1)*a := by
      refine ⟨code b d r,?_⟩
      linear_combination loop - hr'
    have d'' := cop.symm.isCoprime.dvd_of_dvd_mul_right d'
    have e : ((b^r-1 : ℕ):ℤ) = (b:ℤ)^r-1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← e] at d''
    exact_mod_cast d''
  have bc : b.Coprime q := by
    have full : (b^r).Coprime (b^r-1) :=
      (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
    exact (full.of_dvd_right dv).of_dvd_left (dvd_pow_self _ hr.ne')
  let j := q.totient
  have jpos : 0 < j := Nat.totient_pos.mpr (by omega)
  have js : j < q := Nat.totient_lt q hq
  refine ⟨j, jpos, by omega, js, ?_⟩
  have av : 0 < a ∧ a < q := by
    by_cases hz : a=0
    · simp [hz] at cop; omega
    by_cases he : a=q
    · simp [he] at cop; omega
    omega
  have hj := slope_mod b a q v d v0 step j
  have bound := within b q d v r hb (by omega) hd step (by omega) j (by omega)
  obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp (Nat.ModEq.pow_totient bc).symm
  have f : (b:ℤ)^j-1 = (q:ℤ)*w := by exact_mod_cast hw
  have eq : v j - a = (q:ℤ)*(w*a-code b d j) := by
    linear_combination hj + (a:ℤ)*f
  have lt : |v j - (a:ℤ)| < q := by rw [abs_lt]; omega
  have div : (q:ℤ) ∣ v j - (a:ℤ) := ⟨_,eq⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) lt ((dvd_abs _ _).mpr div)))

private theorem intercept_bound (b q r : ℕ) (I v : ℕ → ℤ) (D : ℤ)
    (hb : 1 < b) (hr : 0 < r)
    (bound : ∀ k ≤ r, 0 ≤ v k ∧ v k ≤ q)
    (update : ∀ k, I (k+1) = (b:ℤ)*(I k-v k))
    (near : |I r - I 0| ≤ D) :
    ∀ k ≤ r, |I r - I k| ≤ 2*q+4*D := by
  have hb' : 2 ≤ (b:ℤ) := by omega
  have nd := abs_nonneg (I r - I 0)
  have hbnd := abs_le.mp near
  have back (k : ℕ) (hk : k ≤ r) :
      min (I r) 0 ≤ I k ∧ I k ≤ max (I r) (2*q) := by
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨min_le_left _ _,le_max_left _ _⟩
    | of_succ k h ih =>
      have hv := bound k h.le
      rw [update] at ih
      constructor
      · by_contra! lt
        have hmul := mul_le_mul_of_nonpos_right hb' (show I k-v k ≤ 0 by omega)
        omega
      · by_contra! lt
        have hmul := mul_le_mul_of_nonneg_right hb' (show 0 ≤ I k-v k by omega)
        omega
  have b1 := back 1 hr
  have v0 := bound 0 (by omega)
  rw [show I 1 = (b:ℤ)*(I 0-v 0) from update 0] at b1
  have low : -2*D ≤ I r := by
    by_contra! h
    have hmul := mul_le_mul_of_nonpos_right hb' (show I 0-v 0 ≤ 0 by omega)
    omega
  have high : I r ≤ 2*q+2*D := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right hb' (show 0 ≤ I 0-v 0 by omega)
    omega
  intro k hk
  have := back k hk
  rw [abs_le]
  omega

/-- A second return of the slope forces the end of the block to be close
in time to the first return, whenever the two endpoint intercepts are close. -/
theorem intercept_growth (b a q r s : ℕ) (d : ℕ → ℕ) (v I : ℕ → ℤ) (D : ℤ)
    (hb : 1 < b) (hq : 0 < q) (ha : a ≤ q) (cop : a.Coprime q)
    (hd : ∀ k, d k < b) (v0 : v 0 = a)
    (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k)
    (update : ∀ k, I (k+1) = (b:ℤ)*(I k-v k))
    (integral : ∀ k, v k = a → (q:ℤ) ∣ I k-I 0+(k:ℤ)*a)
    (left : a = 0 → 0 < I 0) (right : a = q → I 0 < 0)
    (loop : v r = a) (hs : 0 < s) (hsr : s ≤ r) (vs : v s = a)
    (near : |I r-I 0| ≤ D) : (b:ℤ)^(r-s) ≤ 2*q+4*D := by
  have bound := within b q d v r hb hq hd step (by omega)
  have shift : ∃ j, 0 < j ∧ j ≤ s ∧ v j = a ∧ I j ≠ I 0 := by
    by_cases big : 1 < q
    · obtain ⟨j,hj,js,jq,vj⟩ := early_return b a q r s v d hb big ha cop hd v0 step loop hs hsr vs
      refine ⟨j,hj,js,vj,?_⟩
      intro eq
      have h := integral j vj
      rw [eq, sub_self, zero_add] at h
      have dv : q ∣ j := by exact_mod_cast cop.symm.isCoprime.dvd_of_dvd_mul_right h
      exact (not_le.mpr jq) (Nat.le_of_dvd hj dv)
    · have qe : q = 1 := by omega
      have first := step 0
      change v 1 = _ at first
      rw [v0, qe, Nat.cast_one, one_mul] at first
      have h₁ := bound 1 (by omega)
      have hd0 := hd 0
      have hb' : 2 ≤ (b:ℤ) := by omega
      have e := update 0
      rw [v0] at e
      refine ⟨1,by decide,hs,?_,?_⟩
      · rcases (show a=0 ∨ a=1 by omega) with h | h
        · rw [h,Nat.cast_zero,mul_zero] at first
          omega
        · rw [h,Nat.cast_one,mul_one] at first
          omega
      · intro eq
        change I 1 = _ at e
        rcases (show a=0 ∨ a=1 by omega) with h | h
        · have hl := left h
          have := mul_le_mul_of_nonneg_right hb' (show 0 ≤ I 0-(a:ℤ) by omega)
          omega
        · have hu := right (by omega)
          have := mul_le_mul_of_nonpos_right hb' (show I 0-(a:ℤ) ≤ 0 by omega)
          omega
  obtain ⟨j,hj,js,vj,neq⟩ := shift
  have per := slopes_repeat b a q r v d hb hq ha hd v0 step loop j (by omega) vj
  have grow (k : ℕ) (hk : k+j ≤ r) :
      I (k+j)-I k = (b:ℤ)^k*(I j-I 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      rw [Nat.succ_add,update,update,per k (by omega),pow_succ']
      linear_combination (b:ℤ)*h
  have h := grow (r-j) (by omega)
  rw [show r-j+j=r by omega] at h
  have h₁ : (1:ℤ) ≤ |I j-I 0| := by
    have := abs_pos.mpr (sub_ne_zero.mpr neq)
    omega
  have nonneg : 0 ≤ (b:ℤ)^(r-j) := by positivity
  calc (b:ℤ)^(r-s)
      ≤ (b:ℤ)^(r-j) := pow_le_pow_right₀ (by omega) (by omega)
    _ ≤ (b:ℤ)^(r-j)*|I j-I 0| := by
      simpa using mul_le_mul_of_nonneg_left h₁ nonneg
    _ = |I r-I (r-j)| := by rw [h,abs_mul,abs_of_nonneg nonneg]
    _ ≤ 2*q+4*D := intercept_bound b q r I v D hb (by omega) bound update near _ (by omega)

#print axioms intercept_growth

/-- Two visits with a common large divisor fix the quotient code between
them exactly. The modulus need not be prime. -/
theorem locked_code (b a q P i j : ℕ) (d : ℕ → ℕ)
    (_hb : 1 < b) (ha : a ≤ q) (_hq : 0 < q) (hd : ∀ k, d k < b)
    (large : q*b^j < P) (first : P ∣ a+q*code b d i)
    (last : P ∣ a+q*code b d (i+j)) :
    (b:ℤ)^j*a - (q:ℤ)*code b (fun k => d (i+k)) j = a := by
  let C := code b (fun k => d (i+k)) j
  have hC : C < b^j := code_lt b (fun k => d (i+k)) (fun k => hd (i+k)) j
  have h₁ := Nat.mul_le_mul_left q (show C+1 ≤ b^j by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left (b^j) ha
  rw [mul_comm (b^j) q] at h₂
  have lt : a+q*C < P := by omega
  have lt' : b^j*a < P := by omega
  have eq : a+q*C = b^j*a := by
    have hl : a+q*code b d (i+j) ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr last
    have hf : a+q*code b d i ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr first
    have sum : a+q*C+b^j*(a+q*code b d i) = b^j*a+(a+q*code b d (i+j)) := by
      rw [code_append b d i j]
      dsimp [C]
      ring
    have m : a+q*C ≡ b^j*a [MOD P] := by
      calc a+q*C ≡ a+q*C+b^j*(a+q*code b d i) [MOD P] := by
              simpa only [mul_zero,add_zero] using (hf.mul_left (b^j)).symm.add_left (a+q*C)
        _ = b^j*a+(a+q*code b d (i+j)) := sum
        _ ≡ b^j*a [MOD P] := by simpa using hl.add_left (b^j*a)
    unfold Nat.ModEq at m
    rwa [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt'] at m
  have e := congrArg (fun u : ℕ => (u:ℤ)) eq
  push_cast at e
  change (b:ℤ)^j*a - (q:ℤ)*C = a
  linear_combination -e

def digit (b n x k : ℕ) : ℕ := b * rumorSeq b n x k / (k+1+n)

/-- Three visits at times i, i+s and i+r with the same modular condition.
If the first and last states lie in a strip of slope a/q, the distance in
time between the last two visits is logarithmic in the scaled strip width. -/
theorem three_visits (b n x a q P i s r : ℕ) (D : ℤ)
    (hb : 1 < b) (hx : x < n) (ha : a ≤ q) (hq : 0 < q) (cop : a.Coprime q)
    (positive : 0 < rumorSeq b n x i) (hs : 0 < s) (hsr : s ≤ r)
    (large : q*b^r < P)
    (first : P ∣ a+q*code b (digit b n x) i)
    (mid : P ∣ a+q*code b (digit b n x) (i+s))
    (last : P ∣ a+q*code b (digit b n x) (i+r))
    (near : |(q:ℤ)*((rumorSeq b n x (i+r):ℤ)-rumorSeq b n x i)-(a:ℤ)*r| ≤ D) :
    (b:ℤ)^(r-s) ≤ 2*q+4*D := by
  have small (k : ℕ) : rumorSeq b n x k < k+n := by
    cases k with
    | zero => simpa [rumorSeq] using hx
    | succ k => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  have hd (k : ℕ) : digit b n x k < b := by
    have := small k
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1+n)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  let d (k : ℕ) := digit b n x (i+k)
  let v (k : ℕ) : ℤ := (b:ℤ)^k*a - (q:ℤ)*code b d k
  let z (k : ℕ) : ℤ := rumorSeq b n x (i+k)
  let m (k : ℕ) : ℤ := (i:ℤ)+k+n
  let I (k : ℕ) : ℤ := (q:ℤ)*z k-v k*m k
  have v0 : v 0 = a := by simp [v,code]
  have step (k : ℕ) : v (k+1) = (b:ℤ)*v k-(q:ℤ)*d k := by
    dsimp [v]
    rw [code,pow_succ']
    push_cast
    ring
  have update (k : ℕ) : I (k+1) = (b:ℤ)*(I k-v k) := by
    have e := congrArg (fun u : ℕ => (u:ℤ)) (Nat.mod_add_div (b*rumorSeq b n x (i+k)) (i+k+1+n))
    have ez : (b:ℤ)*z k = z (k+1)+d k*m (k+1) := by
      dsimp [z,d,digit,m]
      rw [← Nat.add_assoc,rumorSeq]
      push_cast at e ⊢
      linear_combination -e
    have hm : m (k+1) = m k+1 := by dsimp [m]; ring
    dsimp [I]
    rw [step,hm]
    rw [hm] at ez
    linear_combination -(q:ℤ)*ez
  have vr : v r = a := locked_code b a q P i r _ hb ha hq hd large first last
  have ls : q*b^s < P := lt_of_le_of_lt
    (Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) hsr)) large
  have vs : v s = a := locked_code b a q P i s _ hb ha hq hd ls first mid
  have I0 : I 0 = (q:ℤ)*rumorSeq b n x i-(a:ℤ)*((i:ℤ)+n) := by
    simp [I,v0,m,z]
  have integral (k : ℕ) (hk : v k = a) :
      (q:ℤ) ∣ I k-I 0+(k:ℤ)*a := by
    refine ⟨z k-z 0,?_⟩
    dsimp [I,m]
    rw [hk,v0]
    ring
  have left (h : a=0) : 0 < I 0 := by
    rw [I0,h,Nat.cast_zero,zero_mul,sub_zero]
    positivity
  have right (h : a=q) : I 0 < 0 := by
    rw [I0,h]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left (by exact_mod_cast small i) (by omega))
  have dif : I r-I 0 =
      (q:ℤ)*((rumorSeq b n x (i+r):ℤ)-rumorSeq b n x i)-(a:ℤ)*r := by
    rw [I0]
    dsimp [I,z,m]
    rw [vr]
    ring
  exact intercept_growth b a q r s d v I D hb hq ha cop (fun k => hd (i+k))
    v0 step update integral left right vr hs hsr vs (dif.symm ▸ near)

#print axioms three_visits

private theorem determinant_zero (X M u v C E F : ℤ)
    (hM : 2*F < M) (hF : 0 ≤ F)
    (h₁ : |v*(u*X-C*M)| ≤ F) (h₂ : |u*(v*X-E*M)| ≤ F) :
    u*E = v*C := by
  have eq : (u*E-v*C)*M = v*(u*X-C*M)-u*(v*X-E*M) := by ring
  have l := abs_le.mp h₁
  have t := abs_le.mp h₂
  rcases lt_trichotomy (u*E) (v*C) with h | h | h
  · have := mul_le_mul_of_nonneg_right (show u*E-v*C ≤ -1 by omega) (show 0 ≤ M by omega)
    rw [neg_one_mul] at this
    omega
  · exact h
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ u*E-v*C by omega) (show 0 ≤ M by omega)
    rw [one_mul] at this
    omega

private theorem state_bounds (b n x : ℕ) (d : ℕ → ℕ) (z : ℕ → ℤ)
    (z0 : z 0 = x)
    (update : ∀ k, (b:ℤ)*z k = z (k+1) + (d k:ℤ)*((n:ℤ)+k+1)) (k : ℕ) :
    z k + (code b d k:ℤ)*n ≤ (b:ℤ)^k*x ∧
    (b:ℤ)^k*x ≤ z k + (code b d k:ℤ)*((n:ℤ)+k) := by
  induction k with
  | zero => simp [code,z0]
  | succ k ih =>
    have h := update k
    have hl := mul_le_mul_of_nonneg_left ih.1 (Int.natCast_nonneg b)
    have hu := mul_le_mul_of_nonneg_left ih.2 (Int.natCast_nonneg b)
    have hp : (0:ℤ) ≤ (d k:ℤ)*((k:ℤ)+1) := by positivity
    have hp' : (0:ℤ) ≤ (b:ℤ)*code b d k := by positivity
    rw [code,pow_succ']
    push_cast
    constructor <;> linarith

private theorem common_slope (b n x r : ℕ) (d : ℕ → ℕ) (z : ℕ → ℤ) (D : ℤ)
    (hb : 1 < b) (hr : 0 < r) (hD : 0 ≤ D)
    (hd : ∀ k, d k < b) (z0 : z 0 = x)
    (update : ∀ k, (b:ℤ)*z k = z (k+1) + (d k:ℤ)*((n:ℤ)+k+1))
    (large : 2*(D+r)*((b:ℤ)^r)^2 < n) (last : |z r-x| ≤ D) :
    ∃ a q : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ k ≤ r, |z k-x| ≤ D → (b:ℤ)^k*a - (q:ℤ)*code b d k = a := by
  have bp : 1 ≤ (b:ℤ) := by omega
  have cl (k : ℕ) : (code b d k:ℤ) < (b:ℤ)^k := by exact_mod_cast code_lt b d hd k
  have b1 : 1 < b^r := one_lt_pow₀ hb hr.ne'
  obtain ⟨g,a,q,hg,cop,ea,eq⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_right (code b d r) (by omega : 0 < b^r-1))
  have ha : a ≤ q := by
    have h := code_lt b d hd r
    exact le_of_mul_le_mul_right (by omega : a*g ≤ q*g) hg
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at eq; omega)
  have eq' : (b:ℤ)^r-1 = (q:ℤ)*g := by
    have ee := congrArg (fun t : ℕ => (t:ℤ)) eq
    rw [Nat.cast_sub (by omega)] at ee
    simpa using ee
  have ea' : (code b d r:ℤ) = (a:ℤ)*g := by exact_mod_cast ea
  have bound (k l : ℕ) (hk : k ≤ r) (hl : l ≤ r) (near : |z k-x| ≤ D) :
      |((b:ℤ)^l-1)*(((b:ℤ)^k-1)*x-(code b d k:ℤ)*n)| ≤ (D+r)*((b:ℤ)^r)^2 := by
    have br : 1 ≤ (b:ℤ)^r := one_le_pow₀ bp
    have le := pow_le_pow_right₀ bp hk
    have le' := pow_le_pow_right₀ bp hl
    have low := one_le_pow₀ (n := l) bp
    have dc := mul_le_mul_of_nonneg_left br hD
    have kc := mul_le_mul (le_trans (cl k).le le) (show (k:ℤ) ≤ r by omega)
      (Int.natCast_nonneg k) (by omega)
    have h := state_bounds b n x d z z0 update k
    have hh := abs_le.mp near
    have err : |((b:ℤ)^k-1)*x-(code b d k:ℤ)*n| ≤ (D+r)*(b:ℤ)^r := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (b:ℤ)^l-1 by omega)]
    calc _ ≤ (b:ℤ)^r*((D+r)*(b:ℤ)^r) :=
            mul_le_mul (by omega) err (abs_nonneg _) (by omega)
      _ = _ := by ring
  refine ⟨a,q,hq,ha,cop,?_⟩
  intro k hk near
  have h := determinant_zero x n ((b:ℤ)^k-1) ((b:ℤ)^r-1)
      (code b d k) (code b d r) ((D+r)*((b:ℤ)^r)^2)
      (by linarith only [large]) (by positivity)
      (bound k r hk le_rfl near) (bound r k le_rfl hk last)
  rw [eq',ea'] at h
  apply mul_right_cancel₀ (show (g:ℤ) ≠ 0 by omega)
  linear_combination h

private theorem small_period (b a q u w r : ℕ) (d : ℕ → ℕ) (v : ℕ → ℤ)
    (hb : 1 < b) (hq : 0 < q) (ha : a ≤ q) (hd : ∀ k, d k < b)
    (v0 : v 0 = a) (step : ∀ k, v (k+1) = (b:ℤ)*v k - (q:ℤ)*d k)
    (pos : 0 < u) (uw : u < w) (wr : w < r)
    (vu : v u = a) (vw : v w = a) (vr : v r = a) :
    ∃ s, 0 < s ∧ 3*s ≤ r ∧ v s = a := by
  by_cases h : 3*u ≤ r
  · exact ⟨u,pos,h,vu⟩
  by_cases h' : 3*(w-u) ≤ r
  · have eq := slopes_repeat b a q r v d hb hq ha hd v0 step vr u (by omega) vu
      (w-u) (by omega)
    rw [Nat.sub_add_cancel uw.le] at eq
    exact ⟨w-u,by omega,h',eq.symm.trans vw⟩
  have eq := slopes_repeat b a q r v d hb hq ha hd v0 step vr w wr.le vw
    (r-w) (by omega)
  rw [Nat.sub_add_cancel wr.le] at eq
  exact ⟨r-w,by omega,by omega,eq.symm.trans vr⟩

/-- Four nearby states in a short window force its length to be logarithmic
in their spread. The distances in time u, w and r need not be equally spaced.
The starting state x is strictly inside the row of modulus n. -/
theorem four_visits (b n x u w r : ℕ) (D : ℤ)
    (hb : 1 < b) (pos : 0 < x) (hx : x < n) (hu : 0 < u) (uw : u < w) (wr : w < r)
    (large : 2*(D+r)*((b:ℤ)^r)^2 < n)
    (first : |(rumorSeq b n x u:ℤ)-x| ≤ D)
    (mid : |(rumorSeq b n x w:ℤ)-x| ≤ D)
    (last : |(rumorSeq b n x r:ℤ)-x| ≤ D) :
    (b:ℤ)^(r/3) ≤ 2+4*(D+r) := by
  let z (k : ℕ) : ℤ := rumorSeq b n x k
  let d := digit b n x
  have hD : 0 ≤ D := (abs_nonneg _).trans first
  have hd (k : ℕ) : d k < b := by
    have small : rumorSeq b n x k < k+n := by
      cases k with
      | zero => simpa [rumorSeq] using hx
      | succ k => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1+n)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have z0 : z 0 = x := by simp [z,rumorSeq]
  have update (k : ℕ) : (b:ℤ)*z k = z (k+1) + (d k:ℤ)*((n:ℤ)+k+1) := by
    have e := congrArg (fun t : ℕ => (t:ℤ)) (Nat.mod_add_div (b*rumorSeq b n x k) (k+1+n))
    dsimp [z,d,digit]
    rw [rumorSeq]
    push_cast at e ⊢
    linear_combination -e
  obtain ⟨a,q,hq,ha,cop,hit⟩ :=
    common_slope b n x r d z D hb (by omega) hD hd z0 update large last
  let v (k : ℕ) : ℤ := (b:ℤ)^k*a - (q:ℤ)*code b d k
  let I (k : ℕ) : ℤ := (q:ℤ)*z k-v k*((n:ℤ)+k)
  have v0 : v 0 = a := by simp [v,code]
  have step (k : ℕ) : v (k+1) = (b:ℤ)*v k-(q:ℤ)*d k := by
    dsimp [v]
    rw [code,pow_succ']
    push_cast
    ring
  have vr : v r = a := hit r le_rfl last
  obtain ⟨s,hs,short,vs⟩ := small_period b a q u w r d v hb hq ha hd v0 step hu uw wr
    (hit u (by omega) first) (hit w wr.le mid) vr
  have qle : (q:ℤ) ≤ (b:ℤ)^s := by
    have hs' := slope_mod b a q v d v0 step s
    have div : (q:ℤ) ∣ ((b:ℤ)^s-1)*a := by
      refine ⟨code b d s,?_⟩
      linear_combination vs - hs'
    have h' := cop.symm.isCoprime.dvd_of_dvd_mul_right div
    have gt : 1 < (b:ℤ)^s := one_lt_pow₀ (by omega) hs.ne'
    have := Int.le_of_dvd (by omega : 0 < (b:ℤ)^s-1) h'
    omega
  have upd (k : ℕ) : I (k+1) = (b:ℤ)*(I k-v k) := by
    dsimp [I]
    rw [step]
    linear_combination -(q:ℤ)*update k
  have integral (k : ℕ) (hk : v k = a) : (q:ℤ) ∣ I k-I 0+(k:ℤ)*a := by
    refine ⟨z k-z 0,?_⟩
    dsimp [I]
    rw [hk,v0]
    ring
  have left (h : a=0) : 0 < I 0 := by
    simp only [I,v0,z0,h,Nat.cast_zero,zero_mul,sub_zero]
    positivity
  have right (h : a=q) : I 0 < 0 := by
    simp only [I,v0,z0,h,Nat.cast_zero,add_zero]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left (by omega) (by omega))
  have near : |I r-I 0| ≤ (q:ℤ)*(D+r) := by
    change |z r-x| ≤ D at last
    have e := abs_le.mp last
    have e₁ := mul_le_mul_of_nonneg_left e.1 (Int.natCast_nonneg q)
    have e₂ := mul_le_mul_of_nonneg_left e.2 (Int.natCast_nonneg q)
    have e₃ := mul_le_mul_of_nonneg_right (show (a:ℤ) ≤ q by omega) (Int.natCast_nonneg r)
    have e₄ := mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg r)
    dsimp [I]
    rw [vr,v0,z0,abs_le]
    constructor <;> linarith
  have bound := intercept_growth b a q r s d v I ((q:ℤ)*(D+r)) hb hq ha cop hd v0
    step upd integral left right vr hs (by omega) vs near
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℤ) by omega)
  calc (q:ℤ)*(b:ℤ)^(r/3)
      ≤ (b:ℤ)^s*(b:ℤ)^(r/3) := mul_le_mul_of_nonneg_right qle (by positivity)
    _ = (b:ℤ)^(s+r/3) := (pow_add _ _ _).symm
    _ ≤ (b:ℤ)^(r-s) := pow_le_pow_right₀ (by omega) (by omega)
    _ ≤ (q:ℤ)*(2+4*(D+r)) := by linarith only [bound]

#print axioms four_visits

end RumorAffine
