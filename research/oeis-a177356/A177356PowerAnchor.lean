import OMAStatements.S_oeis_a177356

/-! A lower bound on first-zero times near a power checkpoint. The last
theorem applies to the anchor in the pending higher-base reduction. -/

namespace RumorPowerAnchor
open OMA.S_oeis_a177356 (rumorSeq)

def quotient (b n x j : ℕ) : ℕ :=
  (b * rumorSeq b n x j) / (n+j+1)

def digit (b n x j : ℕ) : ℤ := (b : ℤ) - 1 - quotient b n x j

def gap (b n x j : ℕ) : ℤ := (n : ℤ) + j - rumorSeq b n x j

def weights (b n x : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | j+1 =>
      let w := weights b n x j
      ((b : ℤ)*w.1 + digit b n x j,
       (b : ℤ)*w.2 + ((j : ℤ)+1)*digit b n x j)

private theorem state_small (b n x j : ℕ) (hx : x < n) :
    rumorSeq b n x j < n+j := by
  cases j with
  | zero => simpa [rumorSeq] using hx
  | succ j =>
    rw [rumorSeq,show j+1+n=n+(j+1) by omega]
    exact Nat.mod_lt _ (by omega)

private theorem digit_nonneg (b n x j : ℕ) (hb : 0 < b) (hx : x < n) :
    0 ≤ digit b n x j := by
  have hs := state_small b n x j hx
  have hp : b*rumorSeq b n x j < b*(n+j+1) := by
    exact Nat.mul_lt_mul_of_pos_left (by omega) hb
  have hd : quotient b n x j < b :=
    (Nat.div_lt_iff_lt_mul (show 0 < n+j+1 by omega)).mpr hp
  dsimp [digit]
  omega

private theorem gap_step (b n x j : ℕ) :
    ((b : ℤ)-1)*gap b n x (j+1)+b =
      b*(((b : ℤ)-1)*gap b n x j+b) -
        ((b : ℤ)-1)*((n : ℤ)+j+1)*digit b n x j := by
  have h := Nat.mod_add_div (b*rumorSeq b n x j) (n+j+1)
  rw [show n+j+1=j+1+n by omega] at h
  change rumorSeq b n x (j+1)+(j+1+n)*((b*rumorSeq b n x j)/(j+1+n)) =
    b*rumorSeq b n x j at h
  rw [show j+1+n=n+j+1 by omega] at h
  change rumorSeq b n x (j+1)+(n+j+1)*quotient b n x j =
    b*rumorSeq b n x j at h
  zify at h
  unfold gap digit
  push_cast
  linear_combination -((b : ℤ)-1)*h

private theorem unroll (b n x T : ℕ) :
    ((b : ℤ)-1)*gap b n x T+b =
      (b : ℤ)^T*(((b : ℤ)-1)*gap b n x 0+b) -
        ((b : ℤ)-1)*((n : ℤ)*(weights b n x T).1+(weights b n x T).2) := by
  induction T with
  | zero => simp [weights]
  | succ t ih =>
    rw [gap_step, ih, pow_succ]
    simp only [weights]
    ring

private theorem weight_bounds (b n x T : ℕ) (hb : 0 < b) (hx : x < n) :
    0 ≤ (weights b n x T).1 ∧
    0 ≤ (weights b n x T).2 ∧
    (weights b n x T).2 ≤ (T : ℤ)*(weights b n x T).1 := by
  induction T with
  | zero => simp [weights]
  | succ t ih =>
    obtain ⟨hC,hW,hCW⟩ := ih
    have he := digit_nonneg b n x t hb hx
    simp only [weights,Nat.cast_succ]
    refine ⟨by positivity,by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hCW (show 0 ≤ (b : ℤ) by positivity),
      mul_nonneg (show 0 ≤ (b : ℤ) by positivity) hC]

private theorem pow_min_dvd (b a T : ℕ) (hb : 0 < b) :
    min (b^a) (b^T) ∣ b^a ∧ min (b^a) (b^T) ∣ b^T := by
  rcases le_total a T with h | h
  · rw [min_eq_left (Nat.pow_le_pow_right hb h)]
    exact ⟨dvd_refl _,pow_dvd_pow _ h⟩
  · rw [min_eq_right (Nat.pow_le_pow_right hb h)]
    exact ⟨pow_dvd_pow _ h,dvd_refl _⟩

/-- If a normalized seed at offset K+s reaches zero after T steps, the
initial gap g and the time T must satisfy both inequalities. -/
theorem delay (b a s x T : ℕ) (hb : 1 < b) (hx : x < b^a+s)
    (hit : rumorSeq b (b^a+s) x T = 0) :
    let K := b^a
    let g := K+s-x
    min K (b^T)*K ≤ (b-1)*(s+T+2)*(g+2)*b^T ∧ K ≤ (g+2)*b^T := by
  dsimp only
  let K : ℕ := b^a
  let n : ℕ := K+s
  let Q : ℕ := b^T
  let g : ℕ := n-x
  let d : ℤ := (b : ℤ)-1
  let C : ℤ := (weights b n x T).1
  let W : ℤ := (weights b n x T).2
  let D : ℤ := C+1
  let E : ℤ := d*((s : ℤ)*D+W+T)+b
  change min K Q*K ≤ (b-1)*(s+T+2)*(g+2)*Q ∧ K ≤ (g+2)*Q
  have hn : x < n := hx
  have hK : 0 < (K : ℤ) := by dsimp [K]; positivity
  have hQ : 0 < (Q : ℤ) := by dsimp [Q]; positivity
  have hd : 0 < d := by dsimp [d]; omega
  have ⟨hC,hW,hCW⟩ := weight_bounds b n x T (by omega) hn
  change 0 ≤ C at hC
  change 0 ≤ W at hW
  change W ≤ (T : ℤ)*C at hCW
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hE : 0 < E := by
    dsimp only [E]
    positivity
  have gap0 : gap b n x 0 = g := by
    simp [gap,rumorSeq,g,Nat.cast_sub hn.le]
  have gapT : gap b n x T = (n : ℤ)+T := by
    change rumorSeq b n x T = 0 at hit
    simp [gap,hit]
  have identity := unroll b n x T
  rw [gap0,gapT] at identity
  change d*((n : ℤ)+T)+b = (Q : ℤ)*(d*g+b)-d*((n : ℤ)*C+W) at identity
  have ident : (K : ℤ)*d*D+E = (Q : ℤ)*(d*g+b) := by
    dsimp [n] at identity
    dsimp only [E,D]
    linear_combination identity
  have Ebound : E ≤ d*((s : ℤ)+T+2)*D := by
    have h₁ : W+(T : ℤ) ≤ (T : ℤ)*D := by
      dsimp only [D]
      linarith only [hCW]
    have h₂ : (b : ℤ) ≤ 2*d*D := by
      have ht : (b : ℤ) ≤ 2*d := by dsimp [d]; omega
      have hprod := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*d by positivity)
      linarith only [ht,hprod]
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hd.le,h₂]
  have Dbound : (K : ℤ)*D ≤ (Q : ℤ)*((g : ℤ)+2) := by
    have h₁ : (b : ℤ) ≤ 2*d := by dsimp [d]; omega
    apply le_of_mul_le_mul_left ?_ hd
    nlinarith only [ident,hE,mul_le_mul_of_nonneg_left h₁ hQ.le]
  have ⟨hminK,hminQ⟩ := pow_min_dvd b a T (by omega)
  change min K Q ∣ K at hminK
  change min K Q ∣ Q at hminQ
  have fK : ((min K Q : ℕ) : ℤ) ∣ (K : ℤ) := by exact_mod_cast hminK
  have fQ : ((min K Q : ℕ) : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hminQ
  have hf : ((min K Q : ℕ) : ℤ) ∣ E := by
    rw [show E = (Q : ℤ)*(d*g+b)-(K : ℤ)*d*D by linarith only [ident]]
    exact Int.dvd_sub (dvd_mul_of_dvd_left fQ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left fK _) _)
  have hmin := Int.le_of_dvd hE hf
  have hcoeff : 0 ≤ d*((s : ℤ)+T+2) := by positivity
  have hfinal : ((min K Q : ℕ) : ℤ)*K ≤
      d*((s : ℤ)+T+2)*((g : ℤ)+2)*Q := by
    have h1 := mul_le_mul_of_nonneg_right hmin hK.le
    have h2 := mul_le_mul_of_nonneg_right Ebound hK.le
    have h3 := mul_le_mul_of_nonneg_left Dbound hcoeff
    nlinarith only [h1,h2,h3]
  have hKle : (K : ℤ) ≤ ((g : ℤ)+2)*Q := by
    have h := mul_le_mul_of_nonneg_left hD hK.le
    linarith only [h,Dbound]
  constructor
  · have hbt : 1 ≤ b := by omega
    exact_mod_cast (show ((min K Q : ℕ) : ℤ)*K ≤
        ((b-1 : ℕ) : ℤ)*((s : ℤ)+T+2)*((g : ℤ)+2)*Q by
      simpa [d, Nat.cast_sub hbt] using hfinal)
  · exact_mod_cast hKle

/-- For every base and t ≥ 20, the power-offset anchor stays positive
through floor(3*t/2) steps. -/
theorem anchor_survives (b t T : ℕ) (hb : 1 < b) (ht : 20 ≤ t)
    (hT : 2*T ≤ 3*t) :
    rumorSeq b (b^(t+1)+t) (b^(t+1)) T ≠ 0 := by
  intro hit
  let k := t/2
  let K := b^(t+1)
  let C := (b-1)*(t+T+2)*(t+2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 < b^T := by positivity
  have hgap : K+t-K=t := by omega
  have H := (delay b (t+1) t K T hb (by change K<K+t; omega) hit).1
  change min K (b^T)*K ≤ (b-1)*(t+T+2)*(K+t-K+2)*b^T at H
  rw [hgap] at H
  change min K (b^T)*K ≤ C*b^T at H
  have polyn (j : ℕ) : (6*(10+j)+5)*(2*(10+j)+3)<2^(10+j+1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have hc : (6*(10+(j+1))+5)*(2*(10+(j+1))+3) ≤
          2*((6*(10+j)+5)*(2*(10+j)+3)) := by nlinarith
      have h := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
      rw [show 10+(j+1)+1=(10+j+1)+1 by omega,pow_succ]
      simpa only [mul_comm (2 : ℕ) (2^(10+j+1))] using lt_of_le_of_lt hc h
  have hk : 10 ≤ k := by dsimp [k]; omega
  have ht1 : t+T+2 ≤ 6*k+5 := by dsimp [k]; omega
  have ht2 : t+2 ≤ 2*k+3 := by dsimp [k]; omega
  have Hpoly : (6*k+5)*(2*k+3)<2^(k+1) := by
    simpa only [Nat.add_sub_of_le hk] using polyn (k-10)
  have hC : C < b^(k+2) := by
    calc
      C ≤ (b-1)*((6*k+5)*(2*k+3)) := by
        dsimp [C]
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht1 ht2)
      _ < (b-1)*2^(k+1) := Nat.mul_lt_mul_of_pos_left Hpoly (by omega)
      _ ≤ (b-1)*b^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ < b^(k+2) := by
        rw [show k+2=(k+1)+1 by omega,pow_succ b (k+1),mul_comm (b^(k+1)) b]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  by_cases hle : T ≤ t+1
  · rw [min_eq_right (Nat.pow_le_pow_right (by omega : 0 < b) hle),mul_comm (b^T) K] at H
    have h := Nat.le_of_mul_le_mul_right H hQ
    have hkK : b^(k+2) ≤ K := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    exact (not_lt_of_ge (hkK.trans h)) hC
  · rw [min_eq_left (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : t+1≤T))] at H
    have hp : b^(k+2)*b^T ≤ K*K := by
      dsimp only [K]
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    have h := Nat.le_of_mul_le_mul_right (hp.trans H) hQ
    exact (not_lt_of_ge h) hC

private theorem shift (b n x j k : ℕ) :
    rumorSeq b n x (j+k) = rumorSeq b (n+j) (rumorSeq b n x j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (b*rumorSeq b n x (j+k))%(j+k+1+n) =
      (b*rumorSeq b (n+j) (rumorSeq b n x j) k)%(k+1+(n+j))
    rw [ih,show j+k+1+n=k+1+(n+j) by omega]

private theorem seed_one_prefix (b a : ℕ) (hb : 1 < b) (ha : 2 ≤ a) :
    ∀ k ≤ a, rumorSeq b (b^a-1) 1 k = b^k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rumorSeq,ih (by omega),← pow_succ']
    apply Nat.mod_eq_of_lt
    by_cases hk0 : k=0
    · subst k
      have h := Nat.pow_lt_pow_right hb (by omega : 1 < a)
      simp only [zero_add,pow_one] at h ⊢
      omega
    · have h := Nat.pow_le_pow_right (by omega : 0 < b) hk
      have hkpos : 0 < b^a := by positivity
      omega

/-- The anchor at exponent t+1 is exactly the seed-one orbit started at
offset b^(t+1)-1, shifted forward by t+1 steps. -/
theorem anchor_eq_seed_one (b t j : ℕ) (hb : 1 < b) (ht : 0 < t) :
    rumorSeq b (b^(t+1)-1) 1 (t+1+j) =
      rumorSeq b (b^(t+1)+t) (b^(t+1)) j := by
  rw [shift,seed_one_prefix b (t+1) hb (by omega) (t+1) le_rfl]
  have hk : 0 < b^(t+1) := by positivity
  rw [show b^(t+1)-1+(t+1)=b^(t+1)+t by omega]

/-- At offsets one below a power, the seed-one orbit survives the initial
t+1 steps and the subsequent anchor delay. -/
theorem seed_one_survives (b t j : ℕ) (hb : 1 < b) (ht : 20 ≤ t)
    (hj : 2*j ≤ 5*t+2) :
    rumorSeq b (b^(t+1)-1) 1 j ≠ 0 := by
  by_cases h : j ≤ t+1
  · rw [seed_one_prefix b (t+1) hb (by omega) j h]
    positivity
  · obtain ⟨k,hk⟩ : ∃ k, j=t+1+k := ⟨j-(t+1),by omega⟩
    rw [hk,anchor_eq_seed_one b t k hb (by omega)]
    exact anchor_survives b t k hb ht (by omega)

private def lowWeights (n x : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | j+1 =>
      let w := lowWeights n x j
      (2*w.1 + quotient 2 n x j, 2*w.2 + ((j : ℤ)+1)*quotient 2 n x j)

private theorem low_bounds (n x j : ℕ) :
    0 ≤ (lowWeights n x j).1 ∧ 0 ≤ (lowWeights n x j).2 ∧
    (lowWeights n x j).2 ≤ (j : ℤ)*(lowWeights n x j).1 := by
  induction j with
  | zero => simp [lowWeights]
  | succ j ih =>
    obtain ⟨ha,hw,hle⟩ := ih
    simp only [lowWeights,Nat.cast_succ]
    refine ⟨by positivity,by positivity,?_⟩
    nlinarith only [ha,hle]

private theorem low_unroll (n x j : ℕ) :
    (2 : ℤ)^j*x = (rumorSeq 2 n x j : ℤ)+(n : ℤ)*(lowWeights n x j).1+
      (lowWeights n x j).2 := by
  induction j with
  | zero => simp [lowWeights,rumorSeq]
  | succ j ih =>
    have h := gap_step 2 n x j
    norm_num [gap,digit] at h
    rw [pow_succ]
    simp only [lowWeights]
    linear_combination (2 : ℤ)*ih + h

/-- In a binary block of length a at an offset just above 2^a, a
state sufficiently near one end lands near the opposite end. -/
private theorem end_block (a s x : ℕ) (hs : 0 < s) (hx : 0 < x) (hn : x < 2^a+s)
    (small : (s+a+2)*(min x (2^a+s-x)+2) < 2^a) :
    let y := rumorSeq 2 (2^a+s) x a
    0 < y ∧ min y (2^a+s+a-y) ≤ (s+a+2)*(min x (2^a+s-x)+2) := by
  dsimp only
  let K : ℕ := 2^a
  let n : ℕ := K+s
  let y := rumorSeq 2 n x a
  let g := n-x
  change x<n at hn
  change (s+a+2)*(min x g+2)<K at small
  change 0<y ∧ min y (n+a-y) ≤ (s+a+2)*(min x g+2)
  have hy := state_small 2 n x a hn
  change y < n+a at hy
  have hK : 0 < (K : ℤ) := by dsimp [K]; positivity
  have hy' : (y : ℤ) < (K : ℤ)+s+a := by
    exact_mod_cast (show y<K+s+a from hy)
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have hx' : 0 < (x : ℤ) := by exact_mod_cast hx
  have hsa : 0 ≤ (s : ℤ)+a := by positivity
  by_cases hside : x ≤ g
  · rw [min_eq_left hside] at small ⊢
    let A := (lowWeights n x a).1
    let W := (lowWeights n x a).2
    have hcast : ((s : ℤ)+a+2)*((x : ℤ)+2)<K := by exact_mod_cast small
    have hraw := low_unroll n x a
    change (K : ℤ)*x = (y : ℤ)+(n : ℤ)*A+W at hraw
    dsimp [n] at hraw
    have h := show (K : ℤ)*((x : ℤ)-A) = (y : ℤ)+s*A+W by
      linear_combination hraw
    have ⟨hA,hW,hWA⟩ := low_bounds n x a
    change 0≤A at hA
    change 0≤W at hW
    change W≤(a : ℤ)*A at hWA
    have positive : 0 < (x : ℤ)-A := by
      by_contra! hneg
      have hp : 0 < A := by linarith
      nlinarith only [h,hW,Int.natCast_nonneg y,mul_pos hs' hp,
        mul_nonpos_of_nonneg_of_nonpos hK.le hneg]
    have hsum : (s : ℤ)*A+W ≤ ((s : ℤ)+a)*x := by
      have hc := mul_le_mul_of_nonneg_left (show A ≤ (x : ℤ) by omega) hsa
      nlinarith only [hWA,hc]
    have hprod : ((s : ℤ)+a)*((x : ℤ)+1) ≤ ((s : ℤ)+a+2)*((x : ℤ)+2) := by
      exact_mod_cast
        (Nat.mul_le_mul (show s+a ≤ s+a+2 by omega) (show x+1 ≤ x+2 by omega))
    have hd : (x : ℤ)-A=1 := by
      by_contra he
      have hz := mul_le_mul_of_nonneg_left (show 2 ≤ (x : ℤ)-A by omega) hK.le
      nlinarith only [h,hy',hsum,hprod,hcast,hz]
    rw [hd,mul_one] at h
    have hpos : 0 < (y : ℤ) := by nlinarith only [h,hcast,hprod,hsum,hsa]
    have hg : (K : ℤ)+s+a-y ≤ ((s : ℤ)+a+2)*((x : ℤ)+2) := by
      nlinarith only [h,hsum,hprod]
    have hgNat : n+a-y ≤ (s+a+2)*(x+2) := by
      exact_mod_cast (show ((n+a-y : ℕ) : ℤ) ≤ ((s : ℤ)+a+2)*((x : ℤ)+2) by
        rw [Nat.cast_sub hy.le]
        simpa [n] using hg)
    exact ⟨by exact_mod_cast hpos,(min_le_right _ _).trans hgNat⟩
  · have hside' : g ≤ x := by omega
    rw [min_eq_right hside'] at small ⊢
    let C := (weights 2 n x a).1
    let W := (weights 2 n x a).2
    have hcast : ((s : ℤ)+a+2)*((g : ℤ)+2)<K := by exact_mod_cast small
    have hg : gap 2 n x 0 = g := by simp [gap,g,Nat.cast_sub hn.le,rumorSeq]
    have u := unroll 2 n x a
    rw [hg] at u
    norm_num [gap] at u
    change (n : ℤ)+a-y+2 = (K : ℤ)*((g : ℤ)+2)-((n : ℤ)*C+W) at u
    dsimp [n] at u
    have h : (K : ℤ)*((g : ℤ)+2-C) = (K : ℤ)+s+a-y+s*C+W+2 := by
      linear_combination -u
    have ⟨hC,hW,hWC⟩ := weight_bounds 2 n x a (by decide) hn
    change 0≤C at hC
    change 0≤W at hW
    change W≤(a : ℤ)*C at hWC
    have positive : 0 < (g : ℤ)+2-C := by
      by_contra! hneg
      nlinarith only [h,hy',hW,mul_nonneg hs'.le hC,
        mul_nonpos_of_nonneg_of_nonpos hK.le hneg]
    have hsC : (s : ℤ)*C+W ≤ ((s : ℤ)+a)*((g : ℤ)+1) := by
      have hm := mul_le_mul_of_nonneg_left (show C ≤ (g : ℤ)+1 by omega) hsa
      nlinarith only [hWC,hm]
    have hl : ((s : ℤ)+a)*((g : ℤ)+2)+2 ≤ ((s : ℤ)+a+2)*((g : ℤ)+2) := by
      nlinarith only [Int.natCast_nonneg g]
    have hd : (g : ℤ)+2-C=1 := by
      by_contra he
      have hh := mul_le_mul_of_nonneg_left (show 2 ≤ (g : ℤ)+2-C by omega) hK.le
      nlinarith only [h,hsC,hl,Int.natCast_nonneg y,hcast,hh]
    rw [hd,mul_one] at h
    have he : (y : ℤ) ≤ ((s : ℤ)+a+2)*((g : ℤ)+2) := by
      nlinarith only [h,hsC,hl]
    have hp : 0 < (y : ℤ) := by
      nlinarith only [h,hW,hsa,mul_nonneg hs'.le hC]
    exact ⟨by exact_mod_cast hp,(min_le_left _ _).trans (by exact_mod_cast he)⟩

/-- Binary seed-one survival through J+1 full blocks of length a,
under an explicit size inequality on a and J. -/
theorem binary_power_blocks (a J : ℕ) (ha : 2≤a)
    (hsize : (a+1)*((J+2)*a+4)^J < 2^a) :
    rumorSeq 2 (2^a-1) 1 ((J+1)*a) ≠ 0 := by
  let K := 2^a
  let B := (J+2)*a+4
  let n := K+(a-1)
  let y (j : ℕ) := rumorSeq 2 n K (j*a)
  let D (j : ℕ) := min (y j) (n+j*a-y j)
  have hB : 1≤B := by dsimp [B]; omega
  have hK : 0<K := by dsimp [K]; positivity
  have hex (j : ℕ) (hj : j≤J) : 0<y j ∧ D j+2≤(a+1)*B^j := by
    induction j with
    | zero =>
      constructor
      · simpa [y,rumorSeq] using hK
      · have hh : min K (n-K) ≤ a-1 := by
          exact (min_le_right _ _).trans (by dsimp [n]; omega)
        dsimp [D,y]; simp only [Nat.zero_mul, Nat.add_zero, rumorSeq, mul_one]
        omega
    | succ j ih =>
      obtain ⟨hy,hD⟩ := ih (by omega)
      let s := a-1+j*a
      have eq : n+j*a=K+s := by dsimp [n,s]; omega
      have hnY : y j<K+s := by
        rw [← eq]
        exact state_small 2 n K (j*a) (by dsimp [n]; omega)
      have hd : D j = min (y j) (K+s-y j) := by simp [D,eq]
      have hcoeff : s+a+2+2≤B := by
        dsimp [s,B]
        nlinarith only [Nat.mul_le_mul_right a (show j+1≤J by omega),
          Nat.sub_le a 1,show 0≤a by omega]
      have hmul : B*(D j+2)≤(a+1)*B^(j+1) := by
        simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
          Nat.mul_le_mul_left B hD
      have hpoly : (a+1)*B^(j+1) ≤ (a+1)*B^J :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
      have hsm : (s+a+2)*(min (y j) (K+s-y j)+2) < K := by
        rw [← hd]
        exact lt_of_le_of_lt
          ((Nat.mul_le_mul_right _ (show s+a+2≤B by omega)).trans (hmul.trans hpoly)) hsize
      have hstep := end_block a s (y j) (by dsimp [s]; omega) hy hnY hsm
      dsimp only at hstep
      have hshift : y (j+1)=rumorSeq 2 (K+s) (y j) a := by
        simp only [y,Nat.add_mul,one_mul,shift,eq]
      refine ⟨by simpa only [hshift] using hstep.1,?_⟩
      have hDn : D (j+1) ≤ (s+a+2)*(D j+2) := by
        change min (y (j+1)) (n+(j+1)*a-y (j+1)) ≤ (s+a+2)*(D j+2)
        rw [hshift,show n+(j+1)*a=K+s+a by rw [Nat.add_mul,one_mul,← add_assoc,eq],hd]
        exact hstep.2
      have hprod : (s+a+2)*(D j+2)+2 ≤ B*(D j+2) := by
        have hp := Nat.mul_le_mul_right (D j+2) hcoeff
        nlinarith only [hp,show 0≤D j by omega]
      exact (Nat.add_le_add_right hDn 2).trans (hprod.trans hmul)
  have hp := (hex J le_rfl).1
  have he := anchor_eq_seed_one 2 (a-1) (J*a) (by decide) (by omega)
  rw [show a-1+1=a by omega,
    show a+J*a=(J+1)*a by rw [Nat.add_mul,one_mul,Nat.add_comm]] at he
  exact fun hzero => hp.ne' (he.symm.trans hzero)

end RumorPowerAnchor

/-!
## A superlinear delay for the higher-base anchors

The following is a mathematical proof in prose. The Lean results above
give a separate explicit finite bound.

Fix b≥3 and J≥1. For all sufficiently large a, the seed-one orbit at
offset b^a−1 remains positive through (J+1)a steps. Equivalently, the
anchor K at offset K+a−1 remains positive through Ja steps, where K=b^a.

For 0<λ<1 rational with denominator q coprime to b, write d_i for its
ordinary base-b digits and set β(λ)=Σ i*d_i/b^i. These digits are purely
periodic. Use λ=1 with the all-(b−1) word and β(1)=b/(b−1).

Suppose an a-step block begins at modulus K+δ with normalized state
Z_0=Kλ+e, where δ≥1. For interior λ define the reference remainder
λ_i={b^i*λ}. These remainders all lie in [1/q,1−1/q]. While the first
i digits of the actual orbit agree with the reference, its error
e_i=Z_i−Kλ_i obeys e_(i+1)=b*e_i−(δ+i+1)d_(i+1) when it takes the next
reference digit. The same formula holds with λ_i=1 for the all-maximal
word. Therefore the candidate error at step i is at most
b^i(|e|+δ+a), by summing the geometric series of the previous errors.
For interior λ, this candidate is a normalized remainder if the error
bound is <K/q. For λ=1 it is nonnegative if the bound is <K/2, and it
is below the modulus since the previous state is normalized and the
candidate subtracts (b−1) copies of the next modulus. Thus for either
word the actual digits agree through length L whenever
b^L q_0 (|e|+δ+a)<K, taking q_0=q for interior λ and q_0=2 for λ=1.

Let A and W be the digit integer and time weight of the actual a-digit
block, with coefficients b^(a-i) and i*b^(a-i), respectively. The
preceding prefix estimate gives
  |A/K−λ| ≤ b^(-L),  |W/K−β(λ)| ≤ (L+b/(b−1))*b^(-L).
Choose the largest allowed L≤a for all sufficiently large a. Then
K*b^(-L) ≤ b*q_0*(|e|+δ+a), unless L=a, in which case it equals 1.
The exact recurrence gives Z_a/K = Z_0−A−δ A/K−W/K. Consequently the
distance modulo 1 between Z_a/K and −δλ−β(λ) is at most
(δ+a+2)*b^(-L). If δ and |e| are bounded by polynomials in a and the
fractional part λ'={−δλ−β(λ)} stays a fixed distance from 0 and 1, then
Z_a=Kλ'+O((δ+a+2)(|e|+δ+a)). To see the ordinary distance from the
modular one, use 0≤Z_a/K<1+(δ+a)/K, and take a large enough to make
both the modular error and (δ+a)/K smaller than half that fixed distance.

For an interior λ with shortest digit period p, put D=b^p−1, and let
P and C be its digit integer and time weight over one period. Summing
the periodic block series gives λ=P/D and β(λ)=(pP+CD)/D².
For any integer δ, if δλ+β(λ) were an integer, multiplication by D²
and reduction modulo D would give D | pP. Thus q | p. But long
division gives p as the multiplicative order of b modulo q, at most
q−1, a contradiction. In particular λ' belongs to (0,1), and its
denominator is coprime to b. Moreover varying the integer δ gives
only finitely many possible λ', since it only matters modulo q.

The rational slope rule cannot cycle, even if δ varies. Let ℓ be the
largest prime dividing q, with exponent u. Since p divides φ(q), the
exponent of ℓ in p is at most u−1. Write v for the exponent of ℓ in D.
In the numerator (δP+C)D+pP of δλ+β(λ), the last term has ℓ-adic
valuation v−u+v_ℓ(p)<v, and the other term is divisible by ℓ^v.
The new denominator contains ℓ to exponent v+u−v_ℓ(p)≥u+1.
At each step the largest prime factor increases or its exponent
increases. Thus the finite sets of slopes are specific to a fixed
number of blocks.

At the start of block 0 the anchor has λ=1, e=0 and δ=a−1. Its next
slope is (b−2)/(b−1), which lies in (0,1) for b≥3. At block j the
offset correction δ=(j+1)a−1 grows linearly. Inductively, for each
fixed j, there is a finite set of possible slopes and the error is
bounded by a polynomial in a, uniformly on that set. All slopes
after the first block lie in (0,1) and have denominators coprime to b.
The next finite set is separated from 0 and 1, as required by the
estimate. Thus the actual state after Ja steps is positive for all
sufficiently large a. Zero is absorbing, so each earlier state is
positive as well. The Lean lemma anchor_eq_seed_one relates the
anchor back to the seed-one orbit.

More generally, the same induction works for a starting state
Kλ+O(poly(a)) at offset K+O(poly(a)) with nonnegative offset
correction, where λ is any fixed interior rational of denominator
coprime to b. This includes base two for interior λ.

For an explicit sufficient bound, set P_0=2 and P_(j+1)=b^(2P_j).
All slope denominators through block J are at most P=P_J, since their
periods are at most the preceding denominator and β has denominator
dividing (b^p−1)². Set C=(J+2)a+2 and R=2bPC. The same induction
gives survival whenever 4PC R^J<K. Indeed, if |e_j|+C≤C R^j, the
prefix estimate bounds the scaled modular error at the next block
by bPC(|e_j|+C), which is <K/(4P). The next slope is at distance at
least 1/P from both endpoints. Since the normalized upper bound at
that time is below 1+C/K, this modular error is the ordinary error
and |e_(j+1)|+C≤C R^(j+1). The size condition also ensures a prefix
length exists at every block.

The separate Lean theorem binary_power_blocks gives a quantitative
bound for the binary seed-one family. Take
J=⌊a/(4 log₂ a)⌋. For large a, ((J+2)a+4)≤a², so
log₂((a+1)((J+2)a+4)^J)≤log₂(a+1)+a/2<a.
The orbit therefore survives through (J+1)a=Ω(a²/log a) steps.

## Exact endpoints for sufficiently large offsets

Here is a separate all-base consequence of the weighted identity,
useful when testing predecessor coalescence. For a fixed length-t
word of quotient digits let Q=b^t, A=Σ d_i b^(t-i), and
W=Σ i*d_i b^(t-i), with i from 1 to t. Let r be its number of
trailing digits equal to b−1. If the offset n is at least 2Q, then a
nonnegative endpoint y is possible from a normalized seed in class
p modulo b exactly when
  n A+W+y ≡ p Q (mod b Q)
  y < n+t − b(b^r−1)/(b−1).
Indeed, the first condition specifies an integral seed of the given
class. Unroll the recurrence from any suffix of length l. Its
starting state is ((n+t−l)A_l+W_l+y)/b^l, with A_l and W_l the
suffix's digit integer and relative time weight. It is integral
because it is also obtained from the integral seed by applying the
corresponding unrolled integer steps. Nonnegativity is automatic.
The condition that this state be below its modulus is
  y < (n+t−l)(b^l−A_l)−W_l.
For any suffix containing a nonmaximal digit, b^l−A_l≥2 and
W_l≤b(b^l−1)/(b−1)−l, so the right-hand side is at least n+t.
For an all-maximal suffix the bound is n+t−b(b^l−1)/(b−1).
The longest such suffix supplies the strongest condition. Since each
state so obtained is in the ordinary remainder range, the digits
are exactly the orbit's quotients.
-/
