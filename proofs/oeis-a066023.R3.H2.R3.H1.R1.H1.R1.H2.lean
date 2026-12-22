import OMAReductions.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1

-- Credit: @Geespe
-- A066023. The same six quadratic tests handle both ranges of j.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/281350
-- The residue computation and coordinate setup use the reduction by @njridings.
-- Writing k = j-1, the three coordinates k-2, A-2*k-1 and n+1-2*A
-- are nonnegative. Products of these coordinates bound the integer multiples
-- of S in each label. The remaining equalities are excluded in small rings.

open A066023.DominantSquare
open OMA.R_oeis_a066023_R3_H2_R3
open OMA.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1
open private cyclo cubicCarry residualSlope slopeUnit slopeInverse residue
  inverse_identity reduce_label TraceData from OMAReductions.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1

namespace SeventhQuadratics

lemma nearMultiple {S b : ℤ} (_hs : 0 < S) (hd : S ∣ b)
    (hl : -S < b) (hr : b < S) : b = 0 := by
  rcases lt_trichotomy b 0 with h | h | h
  · have := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hd)
    omega
  · exact h
  · have := Int.le_of_dvd h hd
    omega

lemma twoMultiples {S b : ℤ} (hs : 0 < S) (hd : S ∣ b)
    (hl : -S < b) (hr : b < 2*S) : b = 0 ∨ b = S := by
  by_cases h : b < S
  · exact Or.inl (nearMultiple hs hd hl h)
  · have := nearMultiple hs (dvd_sub hd (dvd_refl S)) (by omega) (by omega)
    omega

lemma ranges {n a S k : ℤ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hs : 0 < S)
    (hm : n^2 < 2*S) (hq : S+(n-1)*a=n^2)
    (hc : k*S=(a-1)^3+(3*a-2)*n-n^2) :
    2*a ≤ n+1 ∧ 2*k < a := by
  have hz : 2*a ≤ n+1 := by
    by_contra! he
    nlinarith only [hm,hq,hn,mul_le_mul_of_nonneg_left
      (show n+2 ≤ 2*a by omega) (show 0 ≤ n-1 by omega)]
  refine ⟨hz, ?_⟩
  let x := a-1
  let z := n+1-2*a
  have hx : 0 ≤ x := by unfold x; omega
  have hzp : 0 ≤ z := by unfold z; omega
  have he : (a-2*k)*S = 3*x^2*z + x*z^2 + 6*x*z + x + 3*z^2 + 3*z + 1 := by
    dsimp [x,z]
    linear_combination a*hq - 2*hc
  have hp : 0 < (a-2*k)*S := by rw [he]; positivity
  have := (mul_pos_iff_of_pos_right hs).mp hp
  omega

set_option maxHeartbeats 4000000 in
lemma exclude0 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (1 + n - 3*a - k + n*k + 2*a^2))
    (hd1 : S ∣ (2 + 3*n - 2*a + 4*n*a + 2*n*k - 7*a^2 - 5*a*k + k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((1 + n - 3*a - k + n*k + 2*a^2) - (n^2-(n-1)*a)) := by
    rw [show n^2-(n-1)*a = S by linarith only [hq]]
    exact dvd_sub hd0 (dvd_refl S)
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have h1 : S ∣ ((2 + 3*n - 2*a + 4*n*a + 2*n*k - 7*a^2 - 5*a*k + k^2) - (n^2-(n-1)*a)) := by
    rw [show n^2-(n-1)*a = S by linarith only [hq]]
    exact dvd_sub hd1 (dvd_refl S)
  have e1 := nearMultiple hs h1
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have hmod : ∀ n a k : ZMod 2, k*(n^2-(n-1)*a)=(a-1)^3+(3*a-2)*n-n^2 →
      (1 + n - 3*a - k + n*k + 2*a^2) - (n^2-(n-1)*a) = 0 →
      (2 + 3*n - 2*a + 4*n*a + 2*n*k - 7*a^2 - 5*a*k + k^2) - (n^2-(n-1)*a) = 0 → False := by decide +kernel
  rw [show S = n^2-(n-1)*a by linarith only [hq]] at hc
  apply hmod n a k
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) hc
    push_cast at h
    exact h
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e0
    push_cast at h
    exact h
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e1
    push_cast at h
    exact h

set_option maxHeartbeats 4000000 in
lemma exclude1 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (_hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (1 + n - 4*a - 6*k + 2*n*a - 2*n*k - 3*a^2 + 5*a*k - k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((1 + n - 4*a - 6*k + 2*n*a - 2*n*k - 3*a^2 + 5*a*k - k^2)) := by
    exact hd0
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  linarith only [e0,hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt]

set_option maxHeartbeats 4000000 in
lemma exclude2 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (2 + 2*n - 3*a - k + n*k + 2*a^2))
    (hd1 : S ∣ (3 + 7*n - 7*a + 3*n*a - n*k - 4*a^2 - 3*a*k + k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((2 + 2*n - 3*a - k + n*k + 2*a^2) - (n^2-(n-1)*a)) := by
    rw [show n^2-(n-1)*a = S by linarith only [hq]]
    exact dvd_sub hd0 (dvd_refl S)
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have h1 : S ∣ ((3 + 7*n - 7*a + 3*n*a - n*k - 4*a^2 - 3*a*k + k^2)) := by
    exact hd1
  have e1 := twoMultiples hs h1
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  rcases e1 with e1 | e1
  · have hmod : ∀ n a k : ZMod 5, k*(n^2-(n-1)*a)=(a-1)^3+(3*a-2)*n-n^2 →
        (2 + 2*n - 3*a - k + n*k + 2*a^2) - (n^2-(n-1)*a) = 0 →
        (3 + 7*n - 7*a + 3*n*a - n*k - 4*a^2 - 3*a*k + k^2) = 0 → False := by decide +kernel
    rw [show S = n^2-(n-1)*a by linarith only [hq]] at hc
    apply hmod n a k
    · have h := congrArg (fun v : ℤ => (v : ZMod 5)) hc
      push_cast at h
      exact h
    · have h := congrArg (fun v : ℤ => (v : ZMod 5)) e0
      push_cast at h
      exact h
    · have h := congrArg (fun v : ℤ => (v : ZMod 5)) e1
      push_cast at h
      exact h
  · have hmod : ∀ n a k : ZMod 2, k*(n^2-(n-1)*a)=(a-1)^3+(3*a-2)*n-n^2 →
        (2 + 2*n - 3*a - k + n*k + 2*a^2) - (n^2-(n-1)*a) = 0 →
        (3 + 7*n - 7*a + 3*n*a - n*k - 4*a^2 - 3*a*k + k^2) = (n^2-(n-1)*a) → False := by decide +kernel
    rw [show S = n^2-(n-1)*a by linarith only [hq]] at hc e1
    apply hmod n a k
    · have h := congrArg (fun v : ℤ => (v : ZMod 2)) hc
      push_cast at h
      exact h
    · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e0
      push_cast at h
      exact h
    · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e1
      push_cast at h
      exact h

set_option maxHeartbeats 4000000 in
lemma exclude3 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (2 + 2*n - 4*a - k - n*a + n*k + 2*a^2))
    (hd1 : S ∣ (5 + 5*n - 9*a - 6*k - 3*n*k - 2*a^2 + 7*a*k - k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((2 + 2*n - 4*a - k - n*a + n*k + 2*a^2)) := by
    exact hd0
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have h1 : S ∣ ((5 + 5*n - 9*a - 6*k - 3*n*k - 2*a^2 + 7*a*k - k^2) + (n^2-(n-1)*a)) := by
    rw [show n^2-(n-1)*a = S by linarith only [hq]]
    exact dvd_add hd1 (dvd_refl S)
  have e1 := nearMultiple hs h1
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have hmod : ∀ n a k : ZMod 2, k*(n^2-(n-1)*a)=(a-1)^3+(3*a-2)*n-n^2 →
      (2 + 2*n - 4*a - k - n*a + n*k + 2*a^2) = 0 →
      (5 + 5*n - 9*a - 6*k - 3*n*k - 2*a^2 + 7*a*k - k^2) + (n^2-(n-1)*a) = 0 → False := by decide +kernel
  rw [show S = n^2-(n-1)*a by linarith only [hq]] at hc
  apply hmod n a k
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) hc
    push_cast at h
    exact h
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e0
    push_cast at h
    exact h
  · have h := congrArg (fun v : ℤ => (v : ZMod 2)) e1
    push_cast at h
    exact h

set_option maxHeartbeats 4000000 in
lemma exclude4 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (1 + 2*n - a - k + 4*n*a - 6*a^2 + k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((1 + 2*n - a - k + 4*n*a - 6*a^2 + k^2) - (n^2-(n-1)*a)) := by
    rw [show n^2-(n-1)*a = S by linarith only [hq]]
    exact dvd_sub hd0 (dvd_refl S)
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  have hmod : ∀ n a k : ZMod 3, k*(n^2-(n-1)*a)=(a-1)^3+(3*a-2)*n-n^2 →
      (1 + 2*n - a - k + 4*n*a - 6*a^2 + k^2) - (n^2-(n-1)*a) = 0 → False := by decide +kernel
  rw [show S = n^2-(n-1)*a by linarith only [hq]] at hc
  apply hmod n a k
  · have h := congrArg (fun v : ℤ => (v : ZMod 3)) hc
    push_cast at h
    exact h
  · have h := congrArg (fun v : ℤ => (v : ZMod 3)) e0
    push_cast at h
    exact h

set_option maxHeartbeats 4000000 in
lemma exclude6 {n a k S : ℤ} (hs : 0 < S) (hq : S+(n-1)*a=n^2)
    (_hc : k*S=(a-1)^3+(3*a-2)*n-n^2)
    (hx : 0 ≤ k-2) (hy : 0 ≤ a-2*k-1) (hz : 0 ≤ n+1-2*a)
    (hd0 : S ∣ (-2 - 3*n + 8*a + 2*k + n*a + n*k - 2*a^2 - 2*a*k + k^2)) : False := by
  have hxx := sq_nonneg (k-2)
  have hyy := sq_nonneg (a-2*k-1)
  have hzz := sq_nonneg (n+1-2*a)
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have htt := sq_nonneg (2*(n+1-2*a)-1)
  have h0 : S ∣ ((-2 - 3*n + 8*a + 2*k + n*a + n*k - 2*a^2 - 2*a*k + k^2)) := by
    exact hd0
  have e0 := nearMultiple hs h0
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
    (by linarith only [hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt])
  linarith only [e0,hq,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,htt]


-- A root modulo S fixes all three coordinates as polynomials in t.
set_option maxHeartbeats 6000000 in
lemma allLabels {q : ℕ} {n m A G j : ℤ} (hq : 0<q)
    (hn : 3 ≤ n) (ha : 1 ≤ A) (hm : n^2 < 2*(q:ℤ)) (hj : 3 ≤ j)
    (hSquare : (q:ℤ)+(n-1)*A=n^2) (hFG : cyclo n=G*q)
    (hJ : cubicCarry n A=q*j) (hGA : G*A=n^2*m+1)
    (i : Fin 7) (hi : i ≠ 5) (hRoot : (q:ℤ)∣m-(-(-n)^i.val)) : False := by
  have hpos : 0 < (q:ℤ) := by exact_mod_cast hq
  let k := j-1
  have hc : k*(q:ℤ)=(A-1)^3+(3*A-2)*n-n^2 := by
    unfold cubicCarry at hJ
    unfold k
    linear_combination -hJ - hSquare
  obtain ⟨hnA,hkA⟩ := ranges hn ha hpos hm hSquare hc
  have hx : 0 ≤ k-2 := by unfold k; omega
  have hy : 0 ≤ A-2*k-1 := by omega
  have hz : 0 ≤ n+1-2*A := by omega
  let t := n^5
  have hd : (q:ℤ)∣cyclo n := ⟨G, by simpa [mul_comm] using hFG⟩
  obtain ⟨htn,hft⟩ := fifth_power_branch hd
  change (q:ℤ)∣t^3-n at htn
  change (q:ℤ)∣cyclo t at hft
  have znt : (t:ZMod q)^3=(n:ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 htn
    push_cast at hz
    exact sub_eq_zero.mp hz
  have zft : (t:ZMod q)^6-t^5+t^4-t^3+t^2-t+1=0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hft
    unfold cyclo at hz
    push_cast at hz
    exact hz
  have z7 : (t:ZMod q)^7=-1 := by
    linear_combination ((t:ZMod q)+1)*zft
  have zlift := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (residual_lift hq hSquare hFG hJ hGA)
  change ((m-(k*residualSlope t-2*t):ℤ):ZMod q)=0 at zlift
  unfold residualSlope at zlift
  push_cast at zlift
  have hs : (k:ZMod q)*slopeUnit (t:ZMod q)=2+(-(t:ZMod q)^6)*(m:ZMod q) := by
    unfold slopeUnit
    linear_combination (t:ZMod q)^6 * zlift +
      ((k:ZMod q)*((t:ZMod q)^4-t^3-t^2-t+1)-2) * z7
  have zr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hRoot
  push_cast at zr
  have zm := sub_eq_zero.mp zr
  rw [←znt] at zm
  have hk : (k:ZMod q)=residue i (t:ZMod q) := by
    calc
      (k:ZMod q) = ((k:ZMod q)*slopeUnit (t:ZMod q))*slopeInverse (t:ZMod q) := by
        rw [mul_assoc,inverse_identity (t:ZMod q) zft,mul_one]
      _ = residue i (t:ZMod q) := by
        rw [hs,zm]
        exact reduce_label i (t:ZMod q) zft

  have hta := (trace_congruences hSquare hd).1
  change (q:ℤ) ∣ t^2-t+1-A at hta
  have zat : (t:ZMod q)^2-t+1=(A:ZMod q) := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hta
    push_cast at hh
    exact sub_eq_zero.mp hh
  fin_cases i
  · apply exclude0 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (3*t^2 + t - 3) * zft
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (9*t^4 - 3*t^3 - 8*t^2 + 13*t - 13) * zft
  · apply exclude1 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (-t^4 - 5*t^3 - 2*t^2 + 9*t - 8) * zft
  · apply exclude2 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (3*t^2 + t - 1) * zft
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (9*t^4 - 3*t^3 - 5*t^2 + 8*t - 10) * zft
  · apply exclude3 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (t^2 + 3*t - 3) * zft
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (-t^4 - 5*t^3 - t^2 + 10*t - 12) * zft
  · apply exclude4 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (4*t^4 - 3*t^2 + 5*t - 6) * zft
  · exact hi rfl
  · apply exclude6 hpos hSquare hc hx hy hz
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [←znt, ←zat, hk]
      norm_num [residue]
      linear_combination (t^4 + 3*t^3 - t + 5) * zft

end SeventhQuadratics

open SeventhQuadratics

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro n p r hn hp N Q M F G S A hQF hQlo hQhi hMlo hMhi
    hr hrP hrOrder hrF hrShift hrRoot hrDiff hSlo hSshape hA hCarry hMass hShi hSquare j i hData _ _
  have hM5 : M<n^5 := hMhi.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hFmul : G*S=F := Nat.mul_div_cancel' (Nat.gcd_dvd_left F (n^5-M))
  have hFz : (G:ℤ)*(S:ℤ)=cyclo n := by
    unfold cyclo
    rw [←cyclo_cast n]
    exact_mod_cast hFmul
  have hGN : G∣N := (Nat.gcd_dvd_left F (n^5-M)).trans
    (Nat.div_dvd_of_dvd (shifted_dvd n))
  have hGD : G∣n^5-M := Nat.gcd_dvd_right F (n^5-M)
  have hIdentity : n^2*(n^5-M)+(n^2*M+1)=N := by
    have hScale := congrArg (fun x : ℕ => n^2*x) (Nat.sub_add_cancel hM5.le)
    change n^2*(n^5-M+M)=n^2*n^5 at hScale
    simp only [mul_add] at hScale
    dsimp only [N]
    nlinarith only [hScale]
  have hGA : G*A=n^2*M+1 := by
    apply Nat.mul_div_cancel'
    have hSub := Nat.dvd_sub hGN (dvd_mul_of_dvd_right hGD (n^2))
    rwa [←hIdentity,Nat.add_sub_cancel_left] at hSub
  have hMass1 := hMass 1 (by decide) (by simpa using hMhi)
  have hMassZ : (n:ℤ)^2<2*(S:ℤ) := by
    norm_num at hMass1
    exact_mod_cast hMass1
  have hSquareZ : (S:ℤ)+((n:ℤ)-1)*(A:ℤ)=(n:ℤ)^2 := by
    have hz := congrArg (fun x : ℕ => (x:ℤ)) hSquare
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hz
    exact hz
  have hN : 3≤(n:ℤ) := by exact_mod_cast hn
  have hAZ : 1≤(A:ℤ) := by exact_mod_cast (show 1≤A by omega)
  have hSZ : 0<(S:ℤ) := by exact_mod_cast (show 0<S by omega)
  have hGAZ : (G:ℤ)*(A:ℤ)=(n:ℤ)^2*(M:ℤ)+1 := by exact_mod_cast hGA

  obtain ⟨hj, _, hJ, _, hi, hR, _, _, _, _⟩ := hData
  exact allLabels (q:=S) (by omega) hN hAZ hMassZ hj
    hSquareZ hFz.symm hJ hGAZ i hi hR
