import OMAStatements.S_oeis_a177356

/-!
# A177356. Counting offsets with a prescribed endpoint

For a normalized launch at row n the quotient digits read in time order
form an integer A. Its contribution to the unrolled recursion is
(n+p) A - weight b p A.  We use monotonicity of the weight to charge
multiple occurrences of the same pair of differences.

The final bound concerns a finite set of offsets at a fixed elapsed time.
-/

namespace RumorOffsets
open Finset
open OMA.S_oeis_a177356 (rumorSeq)

def weight (b p a : ℕ) : ℕ :=
  ∑ i ∈ range p, b^(i+1) * (a / b^(i+1))

variable {b p n x y a c t N H Q u : ℕ}

theorem weight_mono (b p : ℕ) (h : a ≤ c) :
    weight b p a ≤ weight b p c := by
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

theorem weight_bound (b p a : ℕ) : weight b p a ≤ p*a := by
  have h := sum_le_card_nsmul (range p) (fun i => b^(i+1)*(a/b^(i+1))) a
    (fun i _ => Nat.mul_div_le a _)
  simpa [weight] using h

lemma weight_step (hb : 1 < b) (ha : a < b^p) (hd : c < b) :
    weight b (p+1) (a+b^p*c) = weight b p a + p*(b^p*c) := by
  have lt : a+b^p*c < b^(p+1) := by
    rw [pow_succ]
    nlinarith only [ha, Nat.mul_le_mul_left (b^p) hd]
  unfold weight
  rw [sum_range_succ, Nat.div_eq_of_lt lt, mul_zero, add_zero]
  have e : p*(b^p*c) = ∑ _i ∈ range p, b^p*c := by simp
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have dvd : b^(i+1) ∣ b^p*c :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (mem_range.mp hi)) _
  obtain ⟨v,hv⟩ := dvd
  rw [hv, Nat.add_mul_div_left _ _ (by positivity), mul_add]

lemma shift (b n x i : ℕ) :
    rumorSeq b n x (i+1) = rumorSeq b (n+1) ((b*x)%(n+1)) i := by
  induction i with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ i ih =>
    rw [rumorSeq, ih]
    conv => rhs; rw [rumorSeq]
    congr 1
    omega

theorem price (hb : 1 < b) (hx : x < n) (p : ℕ) :
    ∃ a < b^p, b^p*x + weight b p a = (n+p)*a + rumorSeq b n x p := by
  induction p generalizing n x with
  | zero => exact ⟨0, by simp, by simp [weight,rumorSeq]⟩
  | succ p ih =>
    obtain ⟨a,ha,h⟩ := ih (Nat.mod_lt (b*x) (by omega : 0 < n+1))
    let d := b*x/(n+1)
    have hd : d < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega : x < n+1) (by omega))
    refine ⟨a+b^p*d, ?_, ?_⟩
    · rw [pow_succ]
      nlinarith only [ha, Nat.mul_le_mul_left (b^p) hd]
    rw [weight_step hb ha hd, shift, pow_succ]
    have e : b*x%(n+1)+(n+1)*d = b*x := Nat.mod_add_div _ _
    nlinarith only [h, congrArg (fun v => b^p*v) e]

/-- All candidate rows satisfy an equation with the same right-hand side. -/
def fits (b p t n a : ℕ) : Prop := (n+p)*a = t + weight b p a

lemma falls {m : ℕ} (ht : 0 < t) (ha : fits b p t n a) (hc : fits b p t m c)
    (hm : n+p < m) : c < a := by
  unfold fits at *
  have hac := weight_bound b p c
  have pos : 0 < a := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at ha; omega
  by_contra! h
  have e := Nat.mul_lt_mul_of_pos_right hm pos
  nlinarith only [ha,hc,hac,e,Nat.mul_le_mul_left m h,Nat.zero_le (weight b p a)]

lemma balance {m : ℕ} (ha : fits b p t n a) (hc : fits b p t m c)
    (hm : n ≤ m) (h : c ≤ a) :
    (n+p)*(a-c) = (m-n)*c + (weight b p a - weight b p c) := by
  have := weight_mono b p h
  unfold fits at *
  rw [Nat.mul_sub, Nat.sub_mul]
  have e := Nat.mul_le_mul_left (n+p) h
  have f := Nat.mul_le_mul_right c hm
  rw [Nat.sub_eq_iff_eq_add e]
  have g := Nat.sub_add_cancel this
  have j := Nat.sub_add_cancel f
  nlinarith only [ha,hc,g,j]

lemma harmonic (C u : ℕ) :
    (∑ i ∈ range (2^u), (C/(i+1)+1)) ≤ (u+1)*C + 2^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have e : 2^(u+1) = 2^u + (2:ℕ)^u := by rw [pow_succ]; omega
    rw [e, sum_range_add]
    have h := sum_le_card_nsmul (range (2^u))
      (fun i => C/(2^u+i+1)+1) (C/2^u+1)
      (fun i _ => Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by positivity)) _)
    simp only [card_range, smul_eq_mul, mul_add, mul_one] at h
    nlinarith only [ih, h, Nat.mul_div_le C (2^u)]

/-- If a key (r,d) repeats, all its rows fit in an interval of width C/d. -/
lemma budget {S : Finset ℕ} (r d f : ℕ → ℕ)
    (hr : ∀ i ∈ S, r i < H) (hd : ∀ i ∈ S, 0 < d i ∧ d i ≤ 2^u)
    (hf : ∀ i ∈ S, ∀ j ∈ S, i < j → f i < f j)
    (rep : ∀ i ∈ S, ∀ j ∈ S, i < j → r i = r j → d i = d j →
      (f j - f i)*d j ≤ 2^u) :
    S.card ≤ H*((u+2)*2^u) := by
  let key := fun i => (r i,d i-1)
  have mem : ∀ i ∈ S, key i ∈ range H ×ˢ range (2^u) := by
    intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (hr i hi), mem_range.mpr (by change d i - 1 < 2^u; have := hd i hi; omega)⟩
  have one (k : ℕ × ℕ) :
      (∑ _i ∈ S with key _i = k, (1:ℕ)) ≤ 2^u/(k.2+1)+1 := by
    let U := S.filter (fun i => key i = k)
    suffices U.card ≤ 2^u/(k.2+1)+1 by simpa [U] using this
    rcases U.eq_empty_or_nonempty with he|he
    · simp [he]
    let i := U.min' he
    obtain ⟨hi,ei⟩ := mem_filter.mp (U.min'_mem he)
    have lo (j) (hj : j ∈ U) : i ≤ j := U.min'_le j hj
    have inc (j) (hj : j ∈ U) : f i ≤ f j := by
      rcases (lo j hj).eq_or_lt with e|e
      · rw [e]
      · exact (hf i hi j (mem_filter.mp hj).1 e).le
    rw [← card_range (2^u/(k.2+1)+1)]
    apply card_le_card_of_injOn (fun j => f j-f i)
    · intro j hj
      change j ∈ U at hj
      obtain ⟨hj',ej⟩ := mem_filter.mp hj
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k.2+1)).mpr
      rcases (lo j hj).eq_or_lt with heq|hlt
      · simp [heq]
      have pi := hd i hi
      have pj := hd j hj'
      have eq := Prod.mk.inj (show (r i,d i-1) = (r j,d j-1) from ei.trans ej.symm)
      have ej2 : k.2 = d j - 1 := (congrArg Prod.snd ej).symm
      rw [show k.2+1 = d j by omega]
      exact rep i hi j hj' hlt eq.1 (by omega)
    · intro j hj l hl eq
      have ij := inc j hj
      have il := inc l hl
      have hj' := (mem_filter.mp (show j ∈ U from hj)).1
      have hl' := (mem_filter.mp (show l ∈ U from hl)).1
      change f j - f i = f l - f i at eq
      rcases lt_trichotomy j l with h|h|h
      · have := hf j hj' l hl' h; omega
      · exact h
      · have := hf l hl' j hj' h; omega
  have h := sum_le_sum (s := range H ×ˢ range (2^u)) fun k _ => one k
  rw [sum_fiberwise_of_maps_to mem (fun _ => (1:ℕ)), sum_product] at h
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
  exact h.trans (Nat.mul_le_mul_left _ (by
    have := harmonic (2^u) u
    rw [Nat.succ_mul (u+1)]; exact this))

lemma repeated {i j r d v w e f : ℕ}
    (hi : (i+p)*d = r*v + e) (hj : (j+p)*d = r*w + f)
    (hvw : w ≤ v) :
    (j-i)*d ≤ f := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  nlinarith only [hi,hj,Nat.mul_le_mul_left r hvw,Nat.zero_le e]

lemma tail_bound (k C M : ℕ) (v : ℕ → ℕ)
    (h : ∑ i ∈ range k, v i ≤ M) :
    ((range k).filter (fun i => C ≤ v i)).card ≤ M/C ∨ C = 0 := by
  by_cases hc : C = 0
  · exact Or.inr hc
  left
  let S := (range k).filter (fun i => C ≤ v i)
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr
  calc
    _ = ∑ _i ∈ S, C := by simp [S]
    _ ≤ ∑ i ∈ S, v i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range k, v i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ M := h

lemma telescope (g : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, g (i+1) ≤ g i) :
    (∑ i ∈ range k, (g i - g (i+1))) + g k = g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_assoc, Nat.sub_add_cancel (h k (by omega))]
    exact ih (fun i hi => h i (by omega))

theorem sequence_bound (f A : ℕ → ℕ) (k : ℕ)
    (ht : 0 < t) (hH : 0 < H)
    (hfit : ∀ i ≤ k, fits b p t (f i) (A i))
    (hinc : ∀ i j, i < j → j ≤ k → f i + p < f j)
    (width : f k ≤ f 0 + N) (size : A 0 ≤ Q) :
    k ≤ N/H + ((p+1)*Q)/2^u + H*((u+2)*2^u) := by
  let w := fun i => weight b p (A i)
  let d := fun i => A i - A (i+1)
  let r := fun i => f (i+1) - f i
  let g := fun i => A i + w i
  let v := fun i => g i - g (i+1)
  have fall (i j) (hij : i < j) (hj : j ≤ k) : A j < A i :=
    falls ht (hfit i (by omega)) (hfit j hj) (hinc i j hij hj)
  have wd (i) (hi : i < k) : w (i+1) ≤ w i :=
    weight_mono b p (fall i (i+1) (by omega) hi).le
  have gd (i) (hi : i < k) : g (i+1) ≤ g i :=
    Nat.add_le_add (fall i (i+1) (by omega) hi).le (wd i hi)
  have vsum : ∑ i ∈ range k, v i ≤ (p+1)*Q := by
    have e : (∑ i ∈ range k, v i) + g k = g 0 := telescope g k gd
    have h : w 0 ≤ p*A 0 := weight_bound b p _
    have h0 : g 0 ≤ (p+1)*A 0 := by unfold g; rw [Nat.succ_mul]; omega
    exact le_trans (by omega : (∑ i ∈ range k, v i) ≤ (p+1)*A 0) (Nat.mul_le_mul_left _ size)
  have rsum : ∑ i ∈ range k, r i ≤ N := by
    have aux (l) (hl : l ≤ k) : (∑ i ∈ range l, r i) + f 0 = f l := by
      induction l with
      | zero => simp
      | succ l ih =>
        have := ih (by omega)
        have e := hinc l (l+1) (by omega) hl
        rw [sum_range_succ, show r l = f (l+1) - f l from rfl]
        omega
    have := aux k le_rfl
    omega
  let S := (range k).filter (fun i => r i < H ∧ v i < 2^u)
  have cover : range k ⊆ (((range k).filter (fun i => H ≤ r i)) ∪
      ((range k).filter (fun i => 2^u ≤ v i))) ∪ S := by
    intro i hi
    simp only [S, mem_union, mem_filter]
    by_cases h : H ≤ r i
    · exact Or.inl (Or.inl ⟨hi,h⟩)
    by_cases hv : 2^u ≤ v i
    · exact Or.inl (Or.inr ⟨hi,hv⟩)
    exact Or.inr ⟨hi,lt_of_not_ge h,lt_of_not_ge hv⟩
  have card := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at card
  have long := (tail_bound k H N r rsum).resolve_right hH.ne'
  have costly := (tail_bound k (2^u) ((p+1)*Q) v vsum).resolve_right (by positivity)
  suffices S.card ≤ H*((u+2)*2^u) by
    exact card.trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add long costly)) this)
  have info (i) (hi : i ∈ S) : i < k ∧ r i < H ∧ v i < 2^u := by
    simpa [S] using hi
  have edge (i) (hi : i < k) :
      (f i + p)*d i = r i*A (i+1) + (w i - w (i+1)) :=
    balance (hfit i hi.le) (hfit (i+1) hi)
      (by have := hinc i (i+1) (by omega) hi; omega) (fall i (i+1) (by omega) hi).le
  apply budget r d f (fun i hi => (info i hi).2.1)
  · intro i hi
    have ⟨hi',_,h⟩ := info i hi
    have := fall i (i+1) (by omega) hi'
    have := wd i hi'
    unfold d
    unfold v g at h
    omega
  · intro i hi j hj lt
    have := hinc i j lt (info j hj).1.le
    omega
  · intro i hi j hj lt er ed
    have ⟨hj',_,h⟩ := info j hj
    have e := edge i (info i hi).1
    rw [er,ed] at e
    have res := repeated e (edge j hj') (fall (i+1) (j+1) (by omega) hj').le
    have := fall j (j+1) (by omega) hj'
    unfold v g at h
    omega

/-- Finite bound for offsets with a prescribed state y at time p.
N is a lower bound on the offsets and an upper bound on their span. -/
theorem count_offsets (S : Finset ℕ)
    (hb : 1 < b) (hN : 0 < N) (hH : 0 < H) (hx : x < N)
    (ht : y < b^p*x) (hq : b^p*x ≤ N*Q + y)
    (bounds : ∀ m ∈ S, N ≤ m ∧ m ≤ 2*N)
    (hit : ∀ m ∈ S, rumorSeq b m x p = y) (u : ℕ) :
    S.card ≤ (p+1)*(1 + (N/H + ((p+1)*Q)/2^u + H*((u+2)*2^u))) := by
  let k := 1 + (N/H + ((p+1)*Q)/2^u + H*((u+2)*2^u))
  by_contra! too
  change (p+1)*k < S.card at too
  let m := fun i : ℕ => if e : i < S.card then S.orderEmbOfFin rfl ⟨i,e⟩ else 0
  have spread (i j : ℕ) (hij : i ≤ j) (hj : j < S.card) : m i + j ≤ m j + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have lt : m j < m (j+1) := by
        simp only [m, dif_pos hj, dif_pos (show j < S.card by omega)]
        exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have := ih (by omega)
      omega
  let f := fun i => m ((p+1)*i)
  have mem (i) (hi : i ≤ k) : f i ∈ S := by
    have lt := (Nat.mul_le_mul_left (p+1) hi).trans_lt too
    simp only [f,m,dif_pos lt]
    apply orderEmbOfFin_mem
  have inc (i j) (hij : i < j) (hj : j ≤ k) : f i+p < f j := by
    have gap := Nat.mul_le_mul_left (p+1) hij
    change (p+1)*(i+1) ≤ (p+1)*j at gap
    rw [Nat.mul_succ] at gap
    have := spread ((p+1)*i) ((p+1)*j) (by omega)
      ((Nat.mul_le_mul_left (p+1) hj).trans_lt too)
    unfold f
    omega
  let t := b^p*x-y
  have sol (i : ℕ) : ∃ a : ℕ, i ≤ k → fits b p t (f i) a ∧ a ≤ Q := by
    by_cases hi : i ≤ k
    · have h := (bounds _ (mem i hi)).1
      obtain ⟨a,_,ha⟩ := price hb (hx.trans_le h) p
      rw [hit _ (mem i hi)] at ha
      refine ⟨a, fun _ => ⟨?_,?_⟩⟩
      · unfold fits t
        omega
      · have hw := weight_bound b p a
        have hn := Nat.mul_le_mul_right a h
        exact le_of_mul_le_mul_left (by nlinarith only [hw,hn,ha,hq] : N*a ≤ N*Q) hN
    · exact ⟨0, by simp [hi]⟩
  choose A hA using sol
  have w : f k ≤ f 0 + N := by
    have := (bounds _ (mem k le_rfl)).2
    have := (bounds _ (mem 0 (Nat.zero_le k))).1
    omega
  have e := sequence_bound (u:=u) f A k (by unfold t; omega : 0 < t) hH
    (fun i hi => (hA i hi).1) inc w (hA 0 (Nat.zero_le k)).2
  unfold k at e
  omega

theorem absorbing (b n x i : ℕ) (hi : rumorSeq b n x i = 0)
    (p : ℕ) (hp : i ≤ p) : rumorSeq b n x p = 0 := by
  induction p, hp using Nat.le_induction with
  | base => exact hi
  | succ p _ ih => rw [rumorSeq, ih, mul_zero, Nat.zero_mod]

/-- Count all offsets giving a zero by a common deadline. -/
theorem early_zeros (S : Finset ℕ) (hb : 1 < b) (hN : 0 < N)
    (hH : 0 < H) (hx : x < N) (pos : 0 < x)
    (hq : b^p*x ≤ N*Q) (bounds : ∀ m ∈ S, N ≤ m ∧ m ≤ 2*N)
    (hit : ∀ m ∈ S, ∃ i ≤ p, rumorSeq b m x i = 0) (u : ℕ) :
    S.card ≤ (p+1)*(1 + (N/H + ((p+1)*Q)/2^u + H*((u+2)*2^u))) := by
  apply count_offsets (y:=0) (p:=p) S hb hN hH hx (by positivity) hq bounds _ u
  intro m hm
  obtain ⟨i,hi,he⟩ := hit m hm
  exact absorbing b m x i he p hi

variable {z : ℕ}

/-- Restart at the state reached after a steps.
See also https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a177356.R5.lean
(OMA.R_oeis_a177356_R5.rumorSeq_shift, via LTS Wiki). -/
lemma restart (b n z a j : ℕ) :
    rumorSeq b n z (a+j) = rumorSeq b (n+a) (rumorSeq b n z a) j := by
  induction j with
  | zero => simp [rumorSeq]
  | succ j ih =>
    rw [← Nat.add_assoc, rumorSeq, ih]
    conv => rhs; rw [rumorSeq]
    congr 1
    omega

lemma spaced (S : Finset ℕ) (bounds : ∀ m ∈ S, N ≤ m ∧ m ≤ 2*N)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+p < j) :
    S.card ≤ N/(p+1)+1 := by
  let slot := fun m => (m-N)/(p+1)
  have diff (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i < j) :
      slot i < slot j := by
    have h := sep i hi j hj hij
    have l := (bounds i hi).1
    have hh := Nat.div_mul_le_self (i-N) (p+1)
    change (i-N)/(p+1)+1 ≤ (j-N)/(p+1)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p+1)).mpr
    rw [Nat.succ_mul]
    omega
  rw [← card_range (N/(p+1)+1)]
  apply card_le_card_of_injOn slot
  · intro i hi
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := bounds i hi; omega))
  · intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((diff i hi j hj h).ne eq).elim
    · exact h
    · exact ((diff j hj i hi h).ne eq.symm).elim

/-- On one trajectory, a set of physical rows carrying the same
positive value x is sparse. The main term comes from spaced visits.
The error term counts short returns by their exact lengths. -/
theorem visits (S : Finset ℕ) (hb : 1 < b) (hN : 0 < N)
    (hH : 0 < H) (hx : x < N) (pos : 0 < x)
    (hq : b^p*x ≤ N*Q) (bounds : ∀ m ∈ S, N ≤ m ∧ m ≤ 2*N)
    (live : ∀ m ∈ S, n ≤ m ∧ rumorSeq b n z (m-n) = x) (u : ℕ) :
    S.card ≤ N/(p+1)+1 +
      p*((p+1)*(1 + (N/H + ((p+1)*Q)/2^u + H*((u+2)*2^u)))) := by
  let U := S.filter (fun i => ∀ j ∈ S, i < j → i+p < j)
  let V := fun j => S.filter (fun i => rumorSeq b i x (j+1) = x)
  have su : U.card ≤ N/(p+1)+1 := by
    apply spaced U (fun i hi => bounds i (mem_filter.mp hi).1)
    exact fun i hi j hj => (mem_filter.mp hi).2 j (mem_filter.mp hj).1
  have cov : S ⊆ U ∪ (range p).biUnion V := by
    intro i hi
    by_cases h : ∀ j ∈ S, i < j → i+p < j
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,h⟩))
    push Not at h
    obtain ⟨j,hj,lt,le⟩ := h
    obtain ⟨li,ei⟩ := live i hi
    have ej := (live j hj).2
    have e := restart b n z (i-n) (j-i-1+1)
    rw [show i-n+(j-i-1+1) = j-n by omega, Nat.add_sub_of_le li, ei, ej] at e
    apply mem_union.mpr
    exact Or.inr (mem_biUnion.mpr ⟨j-i-1, mem_range.mpr (by omega),
      mem_filter.mpr ⟨hi,e.symm⟩⟩)
  let R := fun l => (l+1)*(1 + (N/H + ((l+1)*Q)/2^u + H*((u+2)*2^u)))
  have sv (j) (hj : j ∈ range p) : (V j).card ≤ R p := by
    have hl : j+1 ≤ p := mem_range.mp hj
    have gt : x < b^(j+1)*x := by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hb (Nat.succ_ne_zero j)) pos
    have le := (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega : b > 0) hl)).trans hq
    have v : (V j).card ≤ R (j+1) := count_offsets (V j) hb hN hH hx gt
      (le.trans (Nat.le_add_right _ _)) (fun m hm => bounds m (mem_filter.mp hm).1)
      (fun m hm => (mem_filter.mp hm).2) u
    apply v.trans
    unfold R
    exact Nat.mul_le_mul (Nat.succ_le_succ hl)
      (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.div_le_div_right
          (Nat.mul_le_mul_right Q (Nat.succ_le_succ hl))) _) _) _)
  have v := sum_le_card_nsmul (range p) (fun j => (V j).card) (R p) sv
  rw [card_range, smul_eq_mul] at v
  exact (card_le_card cov).trans ((card_union_le _ _).trans
    (Nat.add_le_add su (card_biUnion_le.trans v)))

end RumorOffsets
