import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RumorCycle

/-- A digit block of length `t` acts by
    `(m,z) ↦ (m+t, B*z-A*m-C)`.  These are exactly the two coefficient
    identities for invariance of the line `z = a*m+c`. -/
def InvariantLine (t : ℕ) (B A C : ℤ) (a c : ℚ) : Prop :=
  (B - 1 : ℚ) * a = A ∧ (B - 1 : ℚ) * c = C + t * a

theorem invariantLine_iff (t : ℕ) (B A C : ℤ) (a c : ℚ) :
    InvariantLine t B A C a c ↔
    ∀ m : ℚ, B * (a*m+c) - A*m - C = a*(m+t)+c := by
  constructor
  · rintro ⟨h₁, h₂⟩ m
    linear_combination m * h₁ + h₂
  · intro h
    constructor
    · linear_combination h 1 - h 0
    · linear_combination h 0

/-- The map on lines, in slope / intercept coordinates. -/
def blockMap (t : ℕ) (B A C : ℤ) (l : ℚ × ℚ) : ℚ × ℚ :=
  let a' : ℚ := B*l.1 - A
  (a', B*l.2 - C - t*a')

theorem fixed_iff {t : ℕ} {B A C : ℤ} {l : ℚ × ℚ} :
    blockMap t B A C l = l ↔ InvariantLine t B A C l.1 l.2 := by
  rcases l with ⟨a, c⟩
  simp only [blockMap, Prod.mk.injEq, InvariantLine]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · linear_combination h₁
    · linear_combination h₂ + (t : ℚ) * h₁
  · rintro ⟨h₁,h₂⟩
    constructor
    · linear_combination h₁
    · linear_combination h₂ - (t : ℚ) * h₁

theorem unique_fixed {t : ℕ} {B A C : ℤ} (hB : B ≠ 1)
    {l l' : ℚ × ℚ} (h : blockMap t B A C l = l)
    (h' : blockMap t B A C l' = l') : l = l' := by
  obtain ⟨ha,hc⟩ := fixed_iff.mp h
  obtain ⟨ha',hc'⟩ := fixed_iff.mp h'
  have hne : (B : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hB)
  have hs : l.1 = l'.1 := mul_left_cancel₀ hne (ha.trans ha'.symm)
  rw [hs] at hc
  exact Prod.ext hs (mul_left_cancel₀ hne (hc.trans hc'.symm))

/-- A power of a block sends a line to itself only if its primitive block does,
    when the power has a unique fixed line. -/
theorem fixed_of_power_unique {X : Type*} (f : X → X) (k : ℕ) (x : X)
    (hfix : f^[k] x = x) (hu : ∀ y, f^[k] y = y → x = y) : f x = x := by
  apply Eq.symm
  apply hu
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]

/-- An integral point forces the slope denominator to divide the block length. -/
theorem den_dvd_length {t : ℕ} (ht : 0 < t) {B A C : ℤ} {a c : ℚ}
    (hl : InvariantLine t B A C a c) {m z : ℤ} (hp : (z : ℚ) = a*m+c) :
    a.den ∣ t := by
  obtain ⟨h₁, h₂⟩ := hl
  let k : ℤ := (B-1)*z-A*m-C
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : a = Rat.divInt k t := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff ht').mpr
    dsimp [k]
    push_cast
    linear_combination - (m : ℚ) * h₁ - h₂ - ((B : ℚ)-1) * hp
  simpa only [← he, Int.natCast_dvd_natCast] using Rat.den_dvd k (t : ℤ)

/-- The digit at position `i` of the ordinary long division of `r/q`. -/
def divisionDigit (b q r i : ℕ) : ℕ := (r * b^i % q) * b / q

theorem totient_is_period {b q : ℕ} (h : b.Coprime q) (r i : ℕ) :
    divisionDigit b q r (i + q.totient) = divisionDigit b q r i := by
  obtain hp := Nat.ModEq.pow_totient h
  have hrem : r * b^(i+q.totient) ≡ r * b^i [MOD q] := by
    rw [pow_add, ← mul_assoc]
    simpa using hp.mul_left (r * b^i)
  exact congrArg (fun s => s * b / q) hrem

/-- For the least positive period of ordinary long-division digits, an invariant
    line of that slope contains no lattice point. -/
theorem no_lattice_point_of_least_period {t b r : ℕ} {B A C : ℤ} {a c : ℚ}
    (ht : 0 < t) (hq : 1 < a.den) (hb : b.Coprime a.den)
    (hleast : ∀ s, 0 < s →
      (∀ i, divisionDigit b a.den r (i+s) = divisionDigit b a.den r i) → t ≤ s)
    (hl : InvariantLine t B A C a c) (m z : ℤ) : (z : ℚ) ≠ a*m+c := by
  intro hp
  have h₁ := Nat.le_of_dvd ht (den_dvd_length ht hl hp)
  have h₂ := hleast _ (Nat.totient_pos.mpr (by omega))
    (totient_is_period hb r)
  have h₃ := Nat.totient_lt a.den hq
  omega

/-- The all-zero primitive block fixes only the zero line. -/
theorem zero_digit {b : ℤ} (hb : 1 < b) {l : ℚ × ℚ}
    (h : blockMap 1 b 0 0 l = l) : l = (0, 0) := by
  apply unique_fixed (ne_of_gt hb) h
  simp [blockMap]

/-- The all-maximal primitive block fixes a line strictly above z=m. -/
theorem maximal_digit {b : ℤ} (hb : 1 < b) {l : ℚ × ℚ}
    (h : blockMap 1 b (b-1) (b-1) l = l) :
    l.1 = 1 ∧ 0 < l.2 := by
  obtain ⟨ha,hc⟩ := fixed_iff.mp h
  push_cast at ha hc
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hs : l.1 = 1 := mul_left_cancel₀ (sub_ne_zero.mpr hb'.ne')
    (ha.trans (mul_one _).symm)
  refine ⟨hs, ?_⟩
  rw [hs] at hc
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hb'.le)
  rw [hc]
  linarith

private theorem den_dvd_of_integral_multiple (a : ℚ) {t : ℕ} (ht : 0<t)
    {z : ℤ} (h : t*a = (z : ℚ)) : a.den ∣ t := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : a = Rat.divInt z t := by
    rw [Rat.divInt_eq_div]
    push_cast
    exact (eq_div_iff ht').mpr (by simpa [mul_comm] using h)
  simpa only [← he, Int.natCast_dvd_natCast] using Rat.den_dvd z (t : ℤ)

private theorem slopes_mod_one {b : ℕ} {a : ℕ → ℚ} {d : ℕ → ℤ}
    (hr : ∀ i, a (i+1) = b*a i - d i) (j k : ℕ) :
    ∃ u : ℤ, (b : ℚ)^k * a j - a (j+k) = u := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(b : ℤ)*u+d (j+k), ?_⟩
    rw [Nat.add_succ j k, hr (j+k), pow_succ]
    push_cast
    linear_combination (b : ℚ)*hu

/-- For a periodic sequence of strictly fractional slopes, Euler's totient of
    the first denominator is a period of every slope. -/
theorem periodic_slopes {b p : ℕ} (hb : 1 < b) (hp : 0 < p)
    {a : ℕ → ℚ} {d : ℕ → ℤ} (hr : ∀ i, a (i+1) = b*a i - d i)
    (hs : ∀ i, 0 ≤ a i ∧ a i < 1) (hperiod : a p = a 0) :
    ∀ i, a (i+(a 0).den.totient) = a i := by
  let q := (a 0).den
  have hpow : 1 < b^p := one_lt_pow₀ hb hp.ne'
  obtain ⟨u,hu⟩ := slopes_mod_one hr 0 p
  simp only [zero_add, hperiod] at hu
  have hd : q ∣ b^p-1 := by
    apply den_dvd_of_integral_multiple (a 0) (by omega) (z := u)
    rw [Nat.cast_sub (by omega : 1 ≤ b^p)]
    push_cast
    linear_combination hu
  have hcop : b.Coprime q := by
    have hfull : (b^p).Coprime (b^p-1) :=
      (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
    exact (hfull.of_dvd_right hd).of_dvd_left (dvd_pow_self _ hp.ne')
  have hEuler := Nat.ModEq.pow_totient hcop
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd.mp hEuler.symm)
  have hv' : (b : ℚ)^q.totient - 1 = q*(v : ℚ) := by exact_mod_cast hv
  have hinit : a q.totient = a 0 := by
    obtain ⟨w,hw⟩ := slopes_mod_one hr 0 q.totient
    rw [zero_add] at hw
    have hnum : (q : ℚ) * a 0 = (a 0).num := Rat.den_mul_eq_num _
    have he : Int.fract (a q.totient) = Int.fract (a 0) := by
      apply Int.fract_eq_fract.mpr
      refine ⟨v*(a 0).num-w, ?_⟩
      push_cast
      linear_combination (a 0) * hv' + (v : ℚ) * hnum - hw
    simpa only [Int.fract_eq_self.mpr (hs _)] using he
  intro i
  induction i with
  | zero => simpa using hinit
  | succ i ih =>
    rw [Nat.succ_add, hr, hr, ih]
    have hs₁ := hs (i+q.totient+1)
    have hs₂ := hs (i+1)
    rw [hr, ih] at hs₁
    rw [hr] at hs₂
    have he : d (i+q.totient) = d i := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have hh : ((d (i+q.totient) : ℚ) + 1) ≤ d i := by exact_mod_cast h
        linarith [hs₁.2, hs₂.1]
      · have hh : ((d i : ℚ) + 1) ≤ d (i+q.totient) := by exact_mod_cast h
        linarith [hs₂.2, hs₁.1]
    rw [he]

/-- A full cycle of strictly fractional lines obeying the one-digit updates
    cannot contain a lattice point on its initial line. -/
theorem no_fractional_cycle {b p : ℕ} (hb : 1 < b) (hp : 0 < p)
    {a c : ℕ → ℚ} {d : ℕ → ℤ} (ha : ∀ i, a (i+1) = b*a i - d i)
    (hc : ∀ i, c (i+1) = b*(c i - a i)) (hs : ∀ i, 0 < a i ∧ a i < 1)
    (hpa : a p = a 0) (hpc : ∀ i, c (i+p) = c i) (m z : ℤ) :
    (z : ℚ) ≠ a 0*m + c 0 := by
  intro hz
  let q := (a 0).den
  let t := q.totient
  have hreturn : ∀ i, a (i+t) = a i :=
    periodic_slopes hb hp ha (fun i => ⟨(hs i).1.le, (hs i).2⟩) hpa
  have hdiff : ∀ i : ℕ, c (i+t)-c i = (b : ℚ)^i*(c t-c 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, hc, hc, hreturn, pow_succ]
      linear_combination (b : ℚ)*ih
  have hretc : c t = c 0 := by
    have hd := hdiff p
    rw [add_comm p, hpc, ← zero_add p, hpc] at hd
    have hbp : (1 : ℚ) < (b : ℚ)^p := one_lt_pow₀ (by exact_mod_cast hb) hp.ne'
    rcases mul_eq_zero.mp (show ((b : ℚ)^p - 1)*(c t-c 0) = 0 by
      linear_combination -hd) with h | h
    · linarith
    · exact sub_eq_zero.mp h
  have lattice : ∀ i : ℕ, ∃ y : ℤ, a i * (m+i)+c i = y := by
    intro i
    induction i with
    | zero => exact ⟨z, by simpa using hz.symm⟩
    | succ i ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨(b : ℤ)*y - d i*(m+i+1), ?_⟩
      rw [ha, hc]
      push_cast
      linear_combination (b : ℚ)*hy
  obtain ⟨y,hy⟩ := lattice t
  have h0 := hreturn 0
  rw [zero_add] at h0
  rw [h0, hretc] at hy
  have hq : 1 < q := by
    have hpq : 0 < q := (a 0).den_pos
    by_contra! hh
    have h1 : (a 0).den = 1 := by omega
    have hnum := Rat.mul_den_eq_num (a 0)
    rw [h1] at hnum
    simp only [Nat.cast_one, mul_one] at hnum
    have hbds := hs 0
    rw [hnum] at hbds
    obtain ⟨hlo,hhi⟩ := hbds
    norm_cast at hlo hhi
    omega
  have ht : 0 < t := Nat.totient_pos.mpr (by omega)
  have hdiv : q ∣ t := by
    apply den_dvd_of_integral_multiple (a 0) ht (z := y-z)
    push_cast
    linear_combination hy + hz
  exact (Nat.not_le_of_lt (Nat.totient_lt q hq)) (Nat.le_of_dvd ht hdiv)

end RumorCycle


namespace RumorCycle

private theorem nonneg_of_periodic_growth {b p : ℕ} (hb : 1<b) (hp : 0<p)
    {f : ℕ → ℚ} (hf : ∀ i, f (i+1) ≤ b*f i) (hper : ∀ i, f (i+p) = f i) :
    ∀ i, 0 ≤ f i := by
  intro i
  have bound (k : ℕ) : f (i+k) ≤ (b : ℚ)^k*f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        f (i+k.succ) ≤ b*f (i+k) := hf (i+k)
        _ ≤ b*((b : ℚ)^k*f i) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have h := bound p
  rw [hper] at h
  have hbp : (1 : ℚ) < (b : ℚ)^p := one_lt_pow₀ (by exact_mod_cast hb) hp.ne'
  by_contra! hn
  exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_neg_right hbp hn)

private theorem all_zero_of_periodic_zero {b p : ℕ} (hp : 0<p)
    {f : ℕ → ℚ} (hf : ∀ i, f (i+1) ≤ b*f i) (hper : ∀ i, f (i+p) = f i)
    (hn : ∀ i, 0 ≤ f i) {j : ℕ} (hj : f j = 0) : ∀ i, f i = 0 := by
  have tail (k : ℕ) : f (j+k) = 0 := by
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      apply le_antisymm _ (hn _)
      simpa [Nat.add_assoc, ih] using hf (j+k)
  have rep (i k : ℕ) : f (i + p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.mul_succ, ← Nat.add_assoc, hper] using ih
  intro i
  have hle : j ≤ i + p*j := by nlinarith [Nat.mul_le_mul_right j hp]
  calc
    f i = f (i+p*j) := (rep i j).symm
    _ = f (j + (i+p*j-j)) := by congr 1; omega
    _ = 0 := tail _

/-- A closed walk of digit-line updates with digits in the base-b alphabet
    cannot pass through a lattice point whose state is strictly normalized. -/
theorem no_live_cycle {b p : ℕ} (hb : 1 < b) (hp : 0 < p)
    {a c : ℕ → ℚ} {d : ℕ → ℤ} (ha : ∀ i, a (i+1) = b*a i - d i)
    (hc : ∀ i, c (i+1) = b*(c i - a i)) (hd : ∀ i, 0 ≤ d i ∧ d i < b)
    (hpa : ∀ i, a (i+p) = a i) (hpc : ∀ i, c (i+p) = c i)
    (m z : ℤ) (hz : 0 < z) (hm : z < m) : (z : ℚ) ≠ a 0*m+c 0 := by
  have hlow i : a (i+1) ≤ b*a i := by
    rw [ha]
    have := (hd i).1
    exact sub_le_self _ (by exact_mod_cast this)
  let f (i : ℕ) : ℚ := 1-a i
  have hhigh i : f (i+1) ≤ b*f i := by
    have hd' : (d i : ℚ) + 1 ≤ b := by exact_mod_cast (hd i).2
    dsimp [f]
    rw [ha]
    linarith
  have hpf i : f (i+p) = f i := by simp [f, hpa]
  have hlo := nonneg_of_periodic_growth hb hp hlow hpa
  have hhi := nonneg_of_periodic_growth hb hp hhigh hpf
  have hbp : (1 : ℚ) < (b : ℚ)^p := one_lt_pow₀ (by exact_mod_cast hb) hp.ne'
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  intro hpoint
  by_cases h0 : ∃ i, a i = 0
  · obtain ⟨i, hi⟩ := h0
    have hall := all_zero_of_periodic_zero hp hlow hpa hlo hi
    have hpow (k : ℕ) : c k = (b : ℚ)^k*c 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [hc, hall, sub_zero, ih, pow_succ]; ring
    have hh := hpow p
    rw [← zero_add p, hpc] at hh
    rw [hall, zero_mul, zero_add] at hpoint
    have hpos : 0 < c 0 := by rw [← hpoint]; exact_mod_cast hz
    exact (not_lt_of_ge hh.ge) (by simpa using mul_lt_mul_of_pos_right hbp hpos)
  by_cases h1 : ∃ i, f i = 0
  · obtain ⟨i,hi⟩ := h1
    have hff := all_zero_of_periodic_zero hp hhigh hpf hhi hi
    have hall (k : ℕ) : a k = 1 := (sub_eq_zero.mp (hff k)).symm
    let g (k : ℕ) : ℚ := ((b : ℚ) - 1)*c k - b
    have he (k : ℕ) : g (k+1) = b*g k := by
      simp only [g, hc, hall]
      ring
    have hpow (k : ℕ) : g k = (b : ℚ)^k*g 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [he, ih, pow_succ]; ring
    have hh := hpow p
    have hg : g p = g 0 := by simp only [g, ← hpc 0, zero_add]
    rw [hg] at hh
    have hzero : g 0 = 0 := by
      rcases mul_eq_zero.mp (show ((b : ℚ)^p-1)*g 0=0 by linear_combination -hh) with h | h
      · linarith
      · exact h
    have hcpos : 0 < c 0 := by
      apply pos_of_mul_pos_right _ (sub_nonneg.mpr hb'.le)
      have := sub_eq_zero.mp hzero
      exact this.symm ▸ (by positivity : (0 : ℚ) < b)
    rw [hall, one_mul] at hpoint
    have hm' : (z : ℚ) < m := by exact_mod_cast hm
    linarith
  apply no_fractional_cycle hb hp ha hc (fun i => ?_) (by simpa using hpa 0) hpc m z hpoint
  constructor
  · exact lt_of_le_of_ne (hlo i) (fun h => h0 ⟨i,h.symm⟩)
  · have hh := lt_of_le_of_ne (hhi i) (fun h => h1 ⟨i,h.symm⟩)
    exact sub_pos.mp hh

end RumorCycle
