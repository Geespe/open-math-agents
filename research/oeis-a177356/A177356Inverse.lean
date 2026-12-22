import OMAStatements.S_oeis_a177356

/-! Exact binary inverse orbits. A word lists quotient bits in time order.
`offsetWeight` and `timeWeight` give the two terms in the unrolled recurrence.
`ceiling` is an exclusive upper bound on the terminal state. -/
namespace RumorInverse

def scale (w : List Bool) : ℤ := 2^w.length

def offsetWeight : List Bool → ℤ
  | [] => 0
  | d :: ds => scale ds * (if d then 1 else 0) + offsetWeight ds

def timeWeight : List Bool → ℤ
  | [] => 0
  | d :: ds => offsetWeight (d :: ds) + timeWeight ds

def ceiling (n : ℤ) : List Bool → ℤ
  | [] => n
  | d :: ds => min (ceiling (n+1) ds)
      ((scale (d::ds) - offsetWeight (d::ds))*n - timeWeight (d::ds))
termination_by w => w.length

/-- Every intermediate state, including the seed, is normalized. -/
def follows (n x : ℤ) : List Bool → ℤ → Prop
  | [], y => 0 ≤ x ∧ x < n ∧ x = y
  | d :: ds, y => 0 ≤ x ∧ x < n ∧
      follows (n+1) (2*x-(if d then 1 else 0)*(n+1)) ds y
termination_by w _ => w.length

private theorem scale_pos (w : List Bool) : 0 < scale w := by
  unfold scale; positivity

private theorem weight_nonneg (w : List Bool) : 0 ≤ offsetWeight w := by
  induction w with
  | nil => simp [offsetWeight]
  | cons d ds ih => cases d <;> simp [offsetWeight] <;> linarith [scale_pos ds]

private theorem time_nonneg (w : List Bool) : 0 ≤ timeWeight w := by
  induction w with
  | nil => simp [timeWeight]
  | cons d ds ih => exact add_nonneg (weight_nonneg _) ih

theorem fiber (w : List Bool) (n x y : ℤ) (hn : 0 ≤ n) :
    follows n x w y ↔
      0 ≤ y ∧ y < ceiling n w ∧
      scale w*x = offsetWeight w*n + timeWeight w + y := by
  induction w generalizing n x with
  | nil =>
    simp [follows, ceiling, scale, offsetWeight, timeWeight]
    omega
  | cons d ds ih =>
    let v : ℤ := if d then 1 else 0
    have hn' : 0 ≤ n+1 := by omega
    rw [follows, ih _ _ hn', ceiling, lt_min_iff]
    have hq : scale (d::ds) = 2*scale ds := by simp [scale, pow_succ, mul_comm]
    have heq :
        scale ds*(2*x-v*(n+1)) = offsetWeight ds*(n+1)+timeWeight ds+y ↔
        scale (d::ds)*x = offsetWeight (d::ds)*n+timeWeight (d::ds)+y := by
      rw [hq]
      dsimp [timeWeight,offsetWeight,v]
      constructor <;> intro h <;> linear_combination h
    change (0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < ceiling (n+1) ds ∧ _) ↔ _
    rw [heq]
    have hp := scale_pos (d::ds)
    have hw := mul_nonneg (weight_nonneg (d::ds)) hn
    have ht := time_nonneg (d::ds)
    constructor
    · rintro ⟨_,hx,hy,hcap,h⟩
      exact ⟨hy,⟨hcap,by nlinarith only [mul_lt_mul_of_pos_left hx hp,h]⟩,h⟩
    · rintro ⟨hy,⟨hcap,hl⟩,h⟩
      have hnx : 0 ≤ x := by
        by_contra! hneg
        nlinarith only [mul_neg_of_pos_of_neg hp hneg,h,hw,ht,hy]
      have hx : x < n := by
        by_contra! hge
        nlinarith only [mul_le_mul_of_nonneg_left hge hp.le,hl,h]
      exact ⟨hnx,hx,hy,hcap,h⟩

private theorem scale_cons (d : Bool) (ds : List Bool) :
    scale (d::ds) = 2*scale ds := by simp [scale, pow_succ, mul_comm]

private theorem weight_bounds (w : List Bool) :
    offsetWeight w ≤ scale w - 1 ∧
    (offsetWeight w = scale w - 1 ↔ w.all id = true) := by
  induction w with
  | nil => simp [scale,offsetWeight]
  | cons d ds ih =>
    have hp := scale_pos ds
    obtain ⟨hbound, hfull⟩ := ih
    cases d <;> simp [offsetWeight,scale_cons,List.all_cons, ← hfull] <;> omega

private theorem time_bounds (w : List Bool) :
    timeWeight w ≤ 2*scale w - (w.length : ℤ) - 2 ∧
    (w.all id = true → timeWeight w = 2*scale w - (w.length : ℤ) - 2) := by
  induction w with
  | nil => simp [scale,timeWeight]
  | cons d ds ih =>
    have hw := weight_bounds (d::ds)
    rw [scale_cons] at hw
    simp only [timeWeight,scale_cons,List.length_cons,Nat.cast_add_one]
    constructor
    · omega
    · intro h
      have hds : ds.all id = true := by simpa using (Bool.and_eq_true_iff.mp h).2
      have := hw.2.mpr h
      have := ih.2 hds
      omega

/-- If r is the number of trailing ones then the last state loses 2^(r+1)-2
values from the top of its nominal range. -/
def loss : List Bool → ℤ
  | [] => 0
  | d :: ds => if (d::ds).all id then 2*scale (d::ds)-2 else loss ds

private theorem loss_bounds (w : List Bool) : 0 ≤ loss w ∧ loss w ≤ 2*scale w-2 := by
  induction w with
  | nil => simp [scale,loss]
  | cons d ds ih =>
    have hp := scale_pos ds
    simp only [loss,scale_cons]
    split <;> omega

/-- At large offsets only the terminal run of maximal digits restricts
the range of an inverse word. -/
theorem ceiling_closed (w : List Bool) (n : ℤ) (hn : 2*scale w ≤ n) :
    ceiling n w = n + w.length - loss w := by
  induction w generalizing n with
  | nil => simp [ceiling,loss]
  | cons d ds ih =>
    have hp := scale_pos ds
    have hscale := scale_cons d ds
    have ht := time_bounds (d::ds)
    have hw := weight_bounds (d::ds)
    have hd := loss_bounds ds
    have hn' : 2*scale ds ≤ n+1 := by omega
    rw [ceiling, ih (n+1) hn', loss]
    by_cases h : (d::ds).all id = true
    · rw [if_pos h, ht.2 h, hw.2.mpr h]
      simp only [List.length_cons,Nat.cast_add_one]
      rw [min_eq_right] <;> nlinarith
    · rw [if_neg h]
      have notFull : offsetWeight (d::ds) ≠ scale (d::ds)-1 := fun he => h (hw.2.mp he)
      have gap : 2 ≤ scale (d::ds)-offsetWeight (d::ds) := by omega
      have hprod := mul_le_mul_of_nonneg_right gap (show 0 ≤ n by omega)
      simp only [List.length_cons,Nat.cast_add_one] at ht ⊢
      rw [min_eq_left] <;> nlinarith

open OMA.S_oeis_a177356

private theorem shift_one (n x t : ℕ) :
    rumorSeq 2 n x (t+1) = rumorSeq 2 (n+1) (2*x%(n+1)) t := by
  induction t with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ t ih =>
    change (2*rumorSeq 2 n x (t+1))%((t+1)+1+n) =
      (2*rumorSeq 2 (n+1) (2*x%(n+1)) t)%(t+1+(n+1))
    rw [ih, show (t+1)+1+n = t+1+(n+1) by omega]

private theorem follows_start (n x : ℤ) (w : List Bool) (y : ℤ) (h : follows n x w y) :
    0 ≤ x ∧ x < n := by
  cases w <;> rw [follows] at h <;> exact ⟨h.1,h.2.1⟩

/-- A normalized seed has a word of greedy quotient bits for every length. -/
theorem has_word (n x t : ℕ) (hx : x < n) :
    ∃ w : List Bool, w.length = t ∧ follows n x w (rumorSeq 2 n x t : ℤ) := by
  induction t generalizing n x with
  | zero => exact ⟨[],rfl,by simpa [follows,rumorSeq] using hx⟩
  | succ t ih =>
    obtain ⟨w,hlen,hw⟩ := ih (n+1) (2*x%(n+1)) (Nat.mod_lt _ (by omega))
    rw [shift_one]
    have hxn : (x : ℤ) < n := by exact_mod_cast hx
    by_cases h : 2*x < n+1
    · refine ⟨false::w, by simp [hlen], ?_⟩
      rw [Nat.mod_eq_of_lt h] at hw ⊢
      simpa [follows] using And.intro (Int.natCast_nonneg x) (And.intro hxn hw)
    · have hle : n+1 ≤ 2*x := by omega
      have hrem : 2*x%(n+1) = 2*x-(n+1) := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hw ⊢
      refine ⟨true::w, by simp [hlen], ?_⟩
      rw [follows]
      refine ⟨by positivity,hxn,?_⟩
      simpa [Nat.cast_sub hle] using hw

/-- A word obeying all the intermediate bounds is the actual greedy orbit. -/
theorem endpoint (w : List Bool) (n x y : ℕ) (h : follows n x w y) :
    rumorSeq 2 n x w.length = y := by
  induction w generalizing n x with
  | nil =>
    rw [follows] at h
    have he : (x : ℤ) = y := h.2.2
    change x = y
    exact_mod_cast he
  | cons d w ih =>
    rw [follows] at h
    rcases h with ⟨_, hx, ht⟩
    rw [List.length_cons, shift_one]
    have hr := (follows_start _ _ _ _ ht).1
    have hu := (follows_start _ _ _ _ ht).2
    apply ih
    have hrem : ((2*x%(n+1) : ℕ) : ℤ) =
        2*x-(if d then 1 else 0)*(n+1) := by
      rw [Int.natCast_mod]
      push_cast
      have hmod : (2*(x : ℤ)) % (n+1) = (2*x-(if d then 1 else 0)*(n+1)) % (n+1) := by
        apply Int.modEq_iff_dvd.mpr
        use -(if d then 1 else 0)
        ring
      rw [hmod, Int.emod_eq_of_lt hr hu]
    rw [hrem]
    simpa using ht

/-- The exact parity-sensitive inverse fiber once the offset is at least
twice the binary place value of a word of length t. -/
theorem parity_fiber (n t y : ℕ) (p : ℤ) (hn : 2*(2:ℤ)^t ≤ n) :
    (∃ x : ℕ, x < n ∧ (x : ℤ) ≡ p [ZMOD 2] ∧ rumorSeq 2 n x t = y) ↔
    ∃ w : List Bool, w.length = t ∧ (y : ℤ) < n + t - loss w ∧
      offsetWeight w*n+timeWeight w+y ≡ p*scale w [ZMOD 2*scale w] := by
  constructor
  · rintro ⟨x,hx,hp,rfl⟩
    obtain ⟨w,hlen,hw⟩ := has_word n x t hx
    have hlarge : 2*scale w ≤ n := by simpa [scale,hlen] using hn
    obtain ⟨_,hy,he⟩ := (fiber w n x (rumorSeq 2 n x t) (by positivity)).mp hw
    rw [ceiling_closed w n hlarge,hlen] at hy
    refine ⟨w,hlen,hy,?_⟩
    rw [← he,mul_comm 2]
    simpa only [mul_comm p] using hp.mul_left' (c := scale w)
  · rintro ⟨w,hlen,hy,hmod⟩
    have hlarge : 2*scale w ≤ n := by simpa [scale,hlen] using hn
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    let a : ℤ := p+2*k
    have hf : follows n a w y := by
      apply (fiber w n a y (by positivity)).mpr
      refine ⟨by positivity, by simpa [ceiling_closed w n hlarge,hlen] using hy, ?_⟩
      dsimp [a]
      linear_combination -hk
    obtain ⟨ha,hlt⟩ := follows_start _ _ _ _ hf
    let x := a.toNat
    have hcast : (x : ℤ) = a := Int.toNat_of_nonneg ha
    refine ⟨x,by exact_mod_cast (show (x : ℤ) < n by rwa [hcast]),?_,?_⟩
    · rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-k,by dsimp [a]; ring⟩
    · rw [← hlen]
      exact endpoint w n x y (by rwa [hcast])

private def fourBits (a : Fin 16) : List Bool :=
  [a.val / 8 % 2 == 1, a.val / 4 % 2 == 1, a.val / 2 % 2 == 1, a.val % 2 == 1]

private theorem all_four_words (w : List Bool) (h : w.length = 4) :
    ∃ a : Fin 16, fourBits a = w := by
  rcases w with _ | ⟨a,w⟩ <;> simp_all only [List.length_nil,List.length_cons,Nat.reduceEqDiff]
  rcases w with _ | ⟨b,w⟩ <;> simp_all only [List.length_nil,List.length_cons,Nat.reduceEqDiff]
  rcases w with _ | ⟨c,w⟩ <;> simp_all only [List.length_nil,List.length_cons,Nat.reduceEqDiff]
  rcases w with _ | ⟨d,w⟩ <;> simp_all only [List.length_nil,List.length_cons,Nat.reduceEqDiff]
  have : w = [] := List.length_eq_zero_iff.mp (by omega)
  subst w
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The word v gives an even seed at every endpoint attainable by an odd
seed following u, for the given offset residue modulo 32. -/
private def covers (c : ℤ) (u v : Fin 16) : Prop :=
  let w := fourBits u
  let w' := fourBits v
  (offsetWeight w'-offsetWeight w)*c+timeWeight w'-timeWeight w ≡ -16 [ZMOD 32] ∧
  loss w' ≤ loss w + (((offsetWeight w+1)*c+3+timeWeight w-16-loss w)%32)

private instance (c : ℤ) (u v : Fin 16) : Decidable (covers c u v) := by
  unfold covers
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked_residues (c : ℤ) (hc : c = 12 ∨ c = 20) :
    ∀ u : Fin 16, ∃ v : Fin 16, covers c u v := by
  rcases hc with rfl | rfl <;> decide

/-- Two additional classes of unbounded offsets at which a binary seed
coalesces with a seed from the preceding level after four steps. -/
private theorem coalesces_mod32_large (n x : ℕ) (hn : 32 ≤ n) (hx : x < n)
    (hc : n % 32 = 12 ∨ n % 32 = 20) :
    ∃ z < n-1, rumorSeq 2 n x 4 = rumorSeq 2 (n-1) z 5 := by
  suffices h : ∃ x' : ℕ, x' < n ∧ (x' : ℤ) ≡ 0 [ZMOD 2] ∧
        rumorSeq 2 n x' 4 = rumorSeq 2 n x 4 by
    obtain ⟨a,ha,he,hy⟩ := h
    have haEven : a % 2 = 0 := by
      have he' : a ≡ (0:ℕ) [MOD 2] :=
        Int.natCast_modEq_iff.mp (by simpa using he)
      simpa [Nat.ModEq] using he'
    refine ⟨a/2,by omega,?_⟩
    rw [show 5 = 4+1 by decide, shift_one (n-1) (a/2) 4, show n-1+1 = n by omega]
    rw [show 2*(a/2) = a by omega, Nat.mod_eq_of_lt ha, hy]
  let y := rumorSeq 2 n x 4
  change ∃ x' : ℕ, x' < n ∧ (x' : ℤ) ≡ 0 [ZMOD 2] ∧ rumorSeq 2 n x' 4 = y
  have hnZ : 2*(2:ℤ)^4 ≤ n := by norm_num; omega
  by_cases hpar : (x : ℤ) ≡ 0 [ZMOD 2]
  · exact ⟨x,hx,hpar,rfl⟩
  have ho : (x : ℤ) ≡ 1 [ZMOD 2] := by
    unfold Int.ModEq at *
    omega
  obtain ⟨w,hw,hy,hu⟩ := (parity_fiber n 4 y 1 hnZ).mp ⟨x,hx,ho,rfl⟩
  obtain ⟨u,rfl⟩ := all_four_words w hw |>.imp (fun a h => h.symm)
  let c : ℤ := (n % 32 : ℕ)
  have hc' : c = 12 ∨ c = 20 := by
    rcases hc with he | he
    · left
      change ((n%32 : ℕ) : ℤ) = 12
      exact_mod_cast he
    · right
      change ((n%32 : ℕ) : ℤ) = 20
      exact_mod_cast he
  have hnmod : (n : ℤ) ≡ c [ZMOD 32] := by
    exact Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
  obtain ⟨v,hv⟩ := checked_residues c hc' u
  obtain ⟨hcmod,hgap⟩ := hv
  change offsetWeight (fourBits u)*n+timeWeight (fourBits u)+y ≡ 16 [ZMOD 32] at hu
  have hm := hnmod.mul_left (offsetWeight (fourBits v)-offsetWeight (fourBits u))
  have hdiff := (hm.add_right (timeWeight (fourBits v))).sub_right (timeWeight (fourBits u))
  have hev := (hdiff.trans hcmod).add hu
  have hEven : offsetWeight (fourBits v)*n+timeWeight (fourBits v)+y ≡ 0 [ZMOD 32] := by
    convert hev using 1 <;> ring
  let g : ℤ := n+3-y
  have hg0 := (hnmod.mul_left (offsetWeight (fourBits u)+1)).add_right 3
  have hg1 := (hg0.add_right (timeWeight (fourBits u))).sub hu
  have hG := hg1.sub_right (loss (fourBits u))
  have hGeq : g-loss (fourBits u) ≡
      (offsetWeight (fourBits u)+1)*c+3+timeWeight (fourBits u)-16-loss (fourBits u)
        [ZMOD 32] := by
    convert hG using 1
    dsimp [g]
    ring
  have hnonneg : 0 ≤ g-loss (fourBits u) := by dsimp [g]; omega
  have hremainder := hGeq.eq
  have hlim : loss (fourBits v) ≤ g := by
    have hel : (g-loss (fourBits u))%32 ≤ g-loss (fourBits u) := by omega
    rw [hremainder] at hel
    omega
  apply (parity_fiber n 4 y 0 hnZ).mpr
  exact ⟨fourBits v,rfl,by dsimp [g] at hlim; omega,hEven⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coalesces_mod32 (n x : ℕ) (hx : x < n)
    (hc : n % 32 = 12 ∨ n % 32 = 20) :
    ∃ z < n-1, rumorSeq 2 n x 4 = rumorSeq 2 (n-1) z 5 := by
  by_cases hlarge : 32 ≤ n
  · exact coalesces_mod32_large n x hlarge hx hc
  have hsmall : n = 12 ∨ n = 20 := by omega
  rcases hsmall with rfl | rfl
  · have h : ∀ a : Fin 12, ∃ b : Fin 11, rumorSeq 2 12 a.val 4 = rumorSeq 2 11 b.val 5 := by
      decide
    obtain ⟨b,hb⟩ := h ⟨x,hx⟩
    exact ⟨b.val,b.isLt,hb⟩
  · have h : ∀ a : Fin 20, ∃ b : Fin 19, rumorSeq 2 20 a.val 4 = rumorSeq 2 19 b.val 5 := by
      decide
    obtain ⟨b,hb⟩ := h ⟨x,hx⟩
    exact ⟨b.val,b.isLt,hb⟩

end RumorInverse
