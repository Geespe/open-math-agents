import A177356AffineVisits

/-! A uniform count of hits near any curve of bounded increments.
All indices are measured from the original seed, which can be arbitrary.
The parameter D bounds twice the vertical tolerance, L bounds the increment.
The only condition on the chosen indices, beyond positivity and location,
is a pairwise bound on the variation of the states. -/

namespace RumorAffine
open OMA.S_oeis_a177356 (rumorSeq)

private theorem pow_dominates (b t k : ℕ) (hb : 1 < b) (ht : 4 ≤ t) (hk : 2*t ≤ k) :
    k+1 < b^(k-t) := by
  have init : 2*t+1 < b^t := by
    induction t, ht using Nat.le_induction with
    | base => exact lt_of_lt_of_le (by decide : 2*4+1 < 2^4) (Nat.pow_le_pow_left hb _)
    | succ t h ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (b^t) hb
      omega
  induction k, hk using Nat.le_induction with
  | base => rwa [show 2*t-t=t by omega]
  | succ k h ih =>
    rw [show k+1-t=k-t+1 by omega,pow_succ]
    have := Nat.mul_le_mul_left (b^(k-t)) hb
    omega

private theorem span (b D L t r : ℕ) (hb : 1 < b) (ht : 4 ≤ t)
    (scale : 2+4*D+12*(L+1) ≤ b^t)
    (h : b^(r/3) ≤ 2+4*(D+L*r+r)) : r < 6*t := by
  by_contra! bad
  let k := r/3
  have hk : 2*t ≤ k := by dsimp [k]; omega
  have rle : r ≤ 3*(k+1) := by dsimp [k]; omega
  have bound : 2+4*(D+L*r+r) ≤ (2+4*D+12*(L+1))*(k+1) := by
    have := Nat.mul_le_mul_left L rle
    nlinarith
  have lt := pow_dominates b t k hb ht hk
  have gt : 2+4*(D+L*r+r) < b^k := by
    calc _ ≤ _ := bound
      _ ≤ b^t*(k+1) := Nat.mul_le_mul_right _ scale
      _ < b^t*b^(k-t) := Nat.mul_lt_mul_of_pos_left lt (by positivity)
      _ = b^k := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  exact (not_le.mpr gt) h

private theorem restart (b n x i k : ℕ) :
    rumorSeq b (i+n) (rumorSeq b n x i) k = rumorSeq b n x (i+k) := by
  induction k with
  | zero => simp [rumorSeq]
  | succ k ih =>
    rw [rumorSeq,ih,← Nat.add_assoc i k 1,rumorSeq,show k+1+(i+n)=i+k+1+n by omega]

private theorem four_indices (S : Finset ℕ) (m : ℕ) (hm : 3 ≤ m) (h : m < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S, i < j ∧ j < k ∧ k < l ∧ m ≤ l-i := by
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' ne
  let l := S.max' ne
  have hi : i ∈ S := S.min'_mem ne
  have hl : l ∈ S := S.max'_mem ne
  have lo (a : ℕ) (ha : a ∈ S) : i ≤ a := S.min'_le a ha
  have up (a : ℕ) (ha : a ∈ S) : a ≤ l := S.le_max' a ha
  have size : S.card ≤ l+1-i := by
    have sub : S ⊆ Finset.Icc i l := fun a ha => Finset.mem_Icc.mpr ⟨lo a ha,up a ha⟩
    simpa only [Nat.card_Icc] using Finset.card_le_card sub
  have far : m ≤ l-i := by omega
  have hil : l ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega,hl⟩
  have two : 1 < ((S.erase i).erase l).card := by
    rw [Finset.card_erase_of_mem hil,Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,k,hk,ne'⟩ := Finset.one_lt_card.mp two
  simp only [Finset.mem_erase] at hj hk
  have hj₁ := lo _ hj.2.2
  have hj₂ := up _ hj.2.2
  have hk₁ := lo _ hk.2.2
  have hk₂ := up _ hk.2.2
  rcases lt_or_gt_of_ne ne' with lt | gt
  · exact ⟨i,hi,j,hj.2.2,k,hk.2.2,l,hl,by omega,lt,by omega,far⟩
  · exact ⟨i,hi,k,hk.2.2,j,hj.2.2,l,hl,by omega,gt,by omega,far⟩

/-- On a sufficiently late interval of H steps, at most 6t positive states
can follow a common predictor with the indicated bound on its variation. -/
theorem block_count (b n x A H D L t : ℕ) (S : Finset ℕ)
    (hb : 1 < b) (ht : 4 ≤ t) (scale : 2+4*D+12*(L+1) ≤ b^t)
    (large : 2*(D+(L+1)*H)*(b^H)^2 < A+n)
    (loc : ∀ i ∈ S, 0 < i ∧ A ≤ i ∧ i < A+H ∧ 0 < rumorSeq b n x i)
    (close : ∀ i ∈ S, ∀ j ∈ S, i ≤ j →
      |(rumorSeq b n x j:ℤ)-rumorSeq b n x i| ≤ ↑(D+L*(j-i))) :
    S.card ≤ 6*t := by
  by_contra! big
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,far⟩ := four_indices S (6*t) (by omega) big
  obtain ⟨ipos,ai,_,left⟩ := loc _ hi
  have right : rumorSeq b n x i < i+n := by
    cases i with
    | zero => omega
    | succ v => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  let r := l-i
  have rh : r ≤ H := by have := loc _ hl; dsimp [r]; omega
  have ht₁ : 2*(D+L*r+r)*(b^r)^2 < i+n := by
    have e : D+L*r+r ≤ D+(L+1)*H := by
      rw [add_mul,one_mul]
      have := Nat.mul_le_mul_left L rh
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 e)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) rh) _)) (by omega)
  have near (a : ℕ) (ha : a ∈ S) (hia : i ≤ a) (hal : a ≤ l) :
      |(rumorSeq b (i+n) (rumorSeq b n x i) (a-i):ℤ)-rumorSeq b n x i| ≤ ↑(D+L*r) := by
    rw [restart,Nat.add_sub_of_le hia]
    exact (close _ hi _ ha hia).trans (Int.ofNat_le.mpr
      (Nat.add_le_add_left (Nat.mul_le_mul_left L (Nat.sub_le_sub_right hal i)) D))
  have h := four_visits b (i+n) (rumorSeq b n x i) (j-i) (k-i) r (D+L*r : ℕ)
    hb left right (by omega) (by omega) (by dsimp [r]; omega) (by exact_mod_cast ht₁)
    (near _ hj ij.le (by omega)) (near _ hk (by omega) kl.le) (near _ hl (by omega) le_rfl)
  have lt := span b D L t r hb ht scale (by exact_mod_cast h)
  exact (not_le.mpr lt) far

#print axioms block_count


/-- The count over B consecutive windows of length H. No fixed initial row,
seed bound or common predictor across different windows is needed. -/
theorem window_count (b n x A H D L t B : ℕ) (S : Finset ℕ)
    (hb : 1 < b) (ht : 4 ≤ t) (scale : 2+4*D+12*(L+1) ≤ b^t)
    (large : 2*(D+(L+1)*H)*(b^H)^2 < A+n)
    (loc : ∀ i ∈ S, 0 < i ∧ A ≤ i ∧ i < A+B*H ∧ 0 < rumorSeq b n x i)
    (close : ∀ a < B, ∀ i ∈ S, ∀ j ∈ S, A+a*H ≤ i → i ≤ j → j < A+(a+1)*H →
      |(rumorSeq b n x j:ℤ)-rumorSeq b n x i| ≤ ↑(D+L*(j-i))) :
    S.card ≤ B*(6*t) := by
  induction B generalizing S with
  | zero =>
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have hi' := loc i hi
      simp only [zero_mul,add_zero] at hi'
      omega)
    simp [e]
  | succ B ih =>
    let p (i : ℕ) := i < A+B*H
    have left : (S.filter p).card ≤ B*(6*t) := by
      apply ih
      · intro i hi
        obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
        exact ⟨(loc i hi).1,(loc i hi).2.1,h,(loc i hi).2.2.2⟩
      · intro a ha i hi j hj
        exact close a (by omega) i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have right : (S.filter fun i => ¬p i).card ≤ 6*t := by
      apply block_count b n x (A+B*H) H D L t _ hb ht scale (by omega)
      · intro i hi
        obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
        have hh := loc i hi
        dsimp [p] at h
        rw [Nat.succ_mul] at hh
        omega
      · intro i hi j hj le
        obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj,_⟩ := Finset.mem_filter.mp hj
        exact close B (by omega) i hi j hj (le_of_not_gt h) le (loc j hj).2.2.1
    rw [← Finset.card_filter_add_card_filter_not (s := S) p, Nat.succ_mul]
    exact Nat.add_le_add left right

#print axioms window_count

end RumorAffine
