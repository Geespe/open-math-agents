import OMAStatements.S_oeis_a177356

/-! An exact finite representation criterion for the running modulus recurrence. -/
namespace RumorRuns
open OMA.S_oeis_a177356 (rumorSeq)

variable {b n t i r x : ℕ} {d : ℕ → ℕ} {y : ℕ → ℤ} {c : ℤ}

def price (b n : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b * price b n d k + (k+1+n)*d k

def cap (b n k : ℕ) : ℤ := ((b:ℤ)-1)*(k+(n:ℤ))+b

def gap (b n : ℕ) (y : ℕ → ℤ) (k : ℕ) : ℤ :=
  cap b n k - ((b:ℤ)-1)*y k

def MaxRun (b : ℕ) (d : ℕ → ℕ) (i r : ℕ) : Prop :=
  ∀ j < r, d (i+j)+1 = b

/-- This test only looks at the digits and their positions. -/
def Safe (b n t : ℕ) (c : ℤ) (d : ℕ → ℕ) : Prop :=
  ∀ i r, i+r ≤ t → MaxRun b d i r → c * (b:ℤ)^r ≤ cap b n (i+r)

structure Tape (b n t : ℕ) (d : ℕ → ℕ) (y : ℕ → ℤ) : Prop where
  dig : ∀ i < t, d i < b
  step : ∀ i < t, (b:ℤ)*y i = (i+1+(n:ℤ))*d i + y (i+1)
  last : y t = 0

theorem Tape.transfer (h : Tape b n t d y) (hi : i < t) :
    (b:ℤ)*gap b n y i =
      ((b:ℤ)-1)*(i+1+(n:ℤ))*((b:ℤ)-1-d i) + gap b n y (i+1) := by
  unfold gap cap
  push_cast
  linear_combination (1-(b:ℤ))*h.step i hi

private theorem backwards {P : ℕ → Prop} (ht : P t)
    (hs : ∀ k < t, P (k+1) → P k) (i : ℕ) (hi : i ≤ t) : P i := by
  suffices ∀ a j, j+a=t → P j by exact this (t-i) i (by omega)
  intro a
  induction a with
  | zero => intro j hj; simp only [Nat.add_zero] at hj; exact hj ▸ ht
  | succ a ih => intro j hj; exact hs j (by omega) (ih (j+1) (by omega))

theorem Tape.bounds (h : Tape b n t d y) (hb : 1 < b) (hi : i ≤ t) :
    0 ≤ y i ∧ 0 < gap b n y i := by
  have hb' : (1:ℤ) < b := by omega
  have ha : 0 < (b:ℤ)-1 := by omega
  refine backwards (P:=fun k => 0 ≤ y k ∧ 0 < gap b n y k) ?_ ?_ i hi
  · simp only [gap,cap,h.last,mul_zero,sub_zero]
    exact ⟨le_rfl,by positivity⟩
  · intro k hk prev
    have hd := h.dig k hk
    have h0 : 0 ≤ (b:ℤ)-1-d k := by omega
    constructor
    · apply nonneg_of_mul_nonneg_right _ (by omega : (0:ℤ) < b)
      rw [h.step k hk]
      exact add_nonneg (by positivity) prev.1
    · apply pos_of_mul_pos_right _ (by omega : (0:ℤ) ≤ b)
      rw [h.transfer hk]
      exact add_pos_of_nonneg_of_pos (by positivity) prev.2

theorem Tape.run (h : Tape b n t d y) (hi : i+r ≤ t) (hr : MaxRun b d i r) :
    gap b n y (i+r) = (b:ℤ)^r * gap b n y i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hk := h.transfer (i:=i+r) (by omega)
    have hd := hr r (by omega)
    rw [show (b:ℤ)-1-d (i+r)=0 by omega,mul_zero,zero_add,
      ih (by omega) (fun j hj => hr j (by omega))] at hk
    rw [pow_succ',mul_assoc]
    exact hk.symm

private theorem until_stop (b t : ℕ) (d : ℕ → ℕ) (hi : i ≤ t) :
    ∃ r, i+r ≤ t ∧ MaxRun b d i r ∧ (i+r=t ∨ (i+r < t ∧ d (i+r)+1 ≠ b)) := by
  refine backwards (P:=fun k => ∃ r, k+r ≤ t ∧ MaxRun b d k r ∧
    (k+r=t ∨ (k+r < t ∧ d (k+r)+1 ≠ b))) ?_ ?_ i hi
  · exact ⟨0,le_rfl,fun j hj => by omega,Or.inl rfl⟩
  · rintro k hk ⟨r,hr,hd,he⟩
    by_cases hm : d k+1 = b
    · refine ⟨r+1,by omega,?_,by rwa [show k+(r+1)=k+1+r by omega]⟩
      rintro (_|j) hj
      · exact hm
      · rw [show k+(j+1)=k+1+j by omega]
        exact hd j (by omega)
    · exact ⟨0,hk.le,fun j hj => by omega,Or.inr ⟨hk,hm⟩⟩

theorem Tape.forces_run (h : Tape b n t d y) (hb : 1 < b) (hi : i ≤ t)
    (hextra : (i:ℤ)+n+1 ≤ y i) :
    ∃ r, i+r ≤ t ∧ MaxRun b d i r ∧ cap b n (i+r) ≤ (b:ℤ)^(r+1) := by
  have hb' : (1:ℤ) < b := by omega
  have ha : 0 < (b:ℤ)-1 := by omega
  obtain ⟨r, hr, hd, he⟩ := until_stop b t d hi
  refine ⟨r,hr,hd,?_⟩
  have hgap : gap b n y i ≤ 1 := by
    unfold gap cap
    nlinarith only [mul_le_mul_of_nonneg_left hextra ha.le]
  have aux : cap b n (i+r) ≤ (b:ℤ)*gap b n y (i+r) := by
    rcases he with he | he
    · rw [he,gap,h.last,mul_zero,sub_zero]
      exact le_mul_of_one_le_left (by unfold cap; positivity) hb'.le
    · obtain ⟨hj,he⟩ := he
      have hl := h.dig _ hj
      have h1 : 1 ≤ (b:ℤ)-1-d (i+r) := by omega
      have hl1 := h.bounds hb (i:=i+r+1) (by omega)
      rw [h.transfer hj]
      have hz := le_mul_of_one_le_right
        (show 0 ≤ ((b:ℤ)-1)*((i+r:ℕ)+1+(n:ℤ)) by positivity) h1
      unfold cap
      linarith only [hz,hl1.2]
  rw [h.run hr hd,← mul_assoc,← pow_succ'] at aux
  exact aux.trans (mul_le_of_le_one_right (by positivity) hgap)

/-- The borderline constant b works because every last exceptional state would
    force another exceptional state strictly later on the tape. -/
theorem Tape.strict (h : Tape b n t d y) (hb : 1 < b)
    (hc : (b:ℤ) ≤ c) (hs : Safe b n t c d) (hi : i ≤ t) :
    1 < gap b n y i := by
  have hb' : (1:ℤ) < b := by omega
  have ha : 0 < (b:ℤ)-1 := by omega
  suffices ∀ a j, j+a=t → 1 < gap b n y j by exact this (t-i) i (by omega)
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro j hj
    obtain ⟨k,hk,hr,he⟩ := until_stop b t d (i:=j) (by omega)
    have aux : cap b n (j+k) < (b:ℤ)*gap b n y (j+k) := by
      rcases he with he | ⟨hle,hne⟩
      · rw [he,gap,h.last,mul_zero,sub_zero]
        exact lt_mul_of_one_lt_left (by unfold cap; positivity) hb'
      · have hd := h.dig _ hle
        have h1 : 1 ≤ (b:ℤ)-1-d (j+k) := by omega
        have h2 := ih (t-(j+k+1)) (by omega) (j+k+1) (by omega)
        rw [h.transfer hle]
        have h3 := le_mul_of_one_le_right
          (show 0 ≤ ((b:ℤ)-1)*((j+k:ℕ)+1+(n:ℤ)) by positivity) h1
        unfold cap
        linarith only [h3,h2]
    rw [h.run hk hr,← mul_assoc] at aux
    have hl := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (b:ℤ)^k)).trans
      (hs j k hk hr)
    by_contra! hn
    exact (not_lt_of_ge (mul_le_of_le_one_right
      (by positivity : 0 ≤ (b:ℤ)*b^k) hn)) (hl.trans_lt aux)

theorem Tape.hit (h : Tape b n t d y) (hb : 1 < b)
    (hc : (b:ℤ) ≤ c) (hs : Safe b n t c d) (hx : y 0 = x) :
    rumorSeq b n x t = 0 := by
  have hb' : (1:ℤ) < b := by omega
  have ub (j : ℕ) (hj : j ≤ t) : y j ≤ (j:ℤ)+n := by
    by_contra! hn
    have h1 := h.strict hb hc hs hj
    unfold gap cap at h1
    have h2 : (j:ℤ)+n+1 ≤ y j := by omega
    nlinarith only [h1,mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (b:ℤ)-1)]
  have aux (j : ℕ) (hj : j ≤ t) :
      rumorSeq b n x j = 0 ∨ (rumorSeq b n x j : ℤ) = y j := by
    induction j with
    | zero => exact Or.inr hx.symm
    | succ j ih =>
      rw [rumorSeq]
      rcases ih (by omega) with hz | hy
      · left; rw [hz, mul_zero, Nat.zero_mod]
      have hp := (h.bounds hb hj).1
      have hle := ub (j+1) hj
      let u := (y (j+1)).toNat
      have hu : (u:ℤ) = y (j+1) := Int.toNat_of_nonneg hp
      have hstep : b * rumorSeq b n x j = u + (j+1+n) * d j := by
        have he := h.step j (by omega)
        zify
        rw [hu,hy]
        linarith
      rw [hstep,Nat.add_mul_mod_self_left]
      by_cases eq : u = j+1+n
      · left; rw [eq,Nat.mod_self]
      right
      rw [Nat.mod_eq_of_lt (show u < j+1+n by omega)]
      exact hu
  rcases aux t le_rfl with a | a
  · exact a
  · rw [h.last] at a; exact_mod_cast a

def residue (b n x : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℤ :=
  (b:ℤ)^k*x - price b n d k

theorem of_price (hb : 1 < b) (hc : (b:ℤ) ≤ c)
    (hd : ∀ j < t, d j < b) (hs : Safe b n t c d)
    (he : price b n d t = b^t*x) : rumorSeq b n x t = 0 := by
  have ht : Tape b n t d (residue b n x d) := by
    refine ⟨hd,?_,?_⟩
    · intro j _
      simp only [residue,price,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      ring
    · unfold residue
      rw [he]; push_cast; ring
  exact ht.hit hb hc hs (by simp [residue,price])

def quot (b n x j : ℕ) := b * rumorSeq b n x j / (j+1+n)

theorem iff_price (hb : 1 < b) (hx : x < n)
    (hc : (b:ℤ) ≤ c) (hc' : c ≤ 2*(b:ℤ)-1) :
    rumorSeq b n x t = 0 ↔
      ∃ d : ℕ → ℕ, (∀ j < t, d j < b) ∧ Safe b n t c d ∧ price b n d t = b^t*x := by
  refine ⟨fun hz => ?_, ?_⟩
  · let y : ℕ → ℤ := fun j => rumorSeq b n x j
    let a := quot b n x
    have hl (j : ℕ) : rumorSeq b n x j < j+n := by
      cases j with
      | zero => simpa [rumorSeq] using hx
      | succ j => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
    have ha (j : ℕ) : a j < b := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < j+1+n)).mpr
      exact Nat.mul_lt_mul_of_pos_left ((hl j).trans (by omega)) (by omega)
    have hq (j : ℕ) :
        b * rumorSeq b n x j = rumorSeq b n x (j+1) + (j+1+n)*a j := by
      rw [rumorSeq]; exact (Nat.mod_add_div _ _).symm
    have ht : Tape b n t a y := by
      refine ⟨fun j _ => ha j,?_,by simp [y,hz]⟩
      intro j _
      have hj := hq j
      zify at hj
      dsimp [y]
      linarith only [hj]
    refine ⟨a,ht.dig,?_,?_⟩
    · intro j k hk hr
      have h1 : (1:ℤ) < b := by omega
      have h2 : 0 < (b:ℤ)-1 := by omega
      have h3 : y j + 1 ≤ (j:ℤ)+n := by
        dsimp [y]; have := hl j; omega
      have h4 : c ≤ gap b n y j := by
        unfold gap cap
        nlinarith only [hc',mul_le_mul_of_nonneg_left h3 h2.le]
      have h5 : 0 ≤ y (j+k) := (ht.bounds hb hk).1
      have h6 : gap b n y (j+k) ≤ cap b n (j+k) :=
        sub_le_self _ (mul_nonneg h2.le h5)
      rw [ht.run hk hr] at h6
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h6
    · have htotal (k : ℕ) : price b n a k + rumorSeq b n x k = b^k*x := by
        induction k with
        | zero => simp [price,rumorSeq]
        | succ k ih =>
          rw [price,pow_succ',mul_assoc,← ih,mul_add,hq k]
          omega
      simpa [hz] using htotal t
  · rintro ⟨d,hd,hs,he⟩
    exact of_price hb hc hd hs he

end RumorRuns

