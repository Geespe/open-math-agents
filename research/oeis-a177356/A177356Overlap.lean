import OMAStatements.S_oeis_a177356

/-! Arithmetic of equal quotient blocks for the running modulus recurrence. -/
namespace RumorOverlap
open OMA.S_oeis_a177356 (rumorSeq)

variable {b q : ℤ} {L k : ℕ} {u I d : ℕ → ℤ}

/-- Integer slope numerator and scaled intercept for a pair of states. -/
structure Track (b q : ℤ) (u I d : ℕ → ℤ) (L : ℕ) : Prop where
  slope : ∀ j < L, u (j+1) = b*u j - q*d j
  line : ∀ j < L, I (j+1) = b*(I j-u j)

def state (b n x i : ℕ) : ℤ := rumorSeq b n x i
def digit (b n x i : ℕ) : ℤ := b * rumorSeq b n x i / (i+1+n)

private theorem advance (a n x i : ℕ) :
    state a n x (i+1) = (a:ℤ)*state a n x i - (i+1+(n:ℤ))*digit a n x i := by
  have h := Nat.mod_add_div (a * rumorSeq a n x i) (i+1+n)
  zify at h
  unfold state digit
  rw [rumorSeq]
  push_cast at h ⊢
  linarith

def diff (a n x i p j : ℕ) : ℤ := state a n x (i+p+j) - state a n x (i+j)
def intercept (a n x i p j : ℕ) : ℤ :=
  (p:ℤ)*state a n x (i+j) - ((i:ℤ)+n+j)*diff a n x i p j

theorem from_overlap (a n x i p : ℕ)
    (hs : ∀ j < L, digit a n x (i+p+j) = digit a n x (i+j)) :
    Track a p (diff a n x i p) (intercept a n x i p)
      (fun j => digit a n x (i+j)) L := by
  constructor <;> intro j hj <;> simp only [intercept, diff] <;>
    simp only [← Nat.add_assoc, advance, hs j hj, Nat.cast_add, Nat.cast_one] <;> ring

/-- The estimate is applied backwards from the end of a finite overlap. -/
private theorem reverse_range {f : ℕ → ℤ} {M : ℤ} (hb : 1 < b)
    (hs : ∀ j < L, b*f j - (b-1)*M ≤ f (j+1) ∧ f (j+1) ≤ b*f j)
    (hL : -b^k < f L ∧ f L < M+b^k) (i : ℕ) (hi : i+k ≤ L) :
    0 ≤ f i ∧ f i ≤ M := by
  have aux (r : ℕ) (hr : r ≤ L) :
      f (L-r) * b^r > -b^k ∧ (f (L-r)-M) * b^r < b^k := by
    induction r with
    | zero => simpa using (show f L > -b^k ∧ f L - M < b^k by omega)
    | succ r ih =>
      have a := ih (by omega)
      obtain ⟨h1,h2⟩ := hs (L-(r+1)) (by omega)
      rw [show L-(r+1)+1 = L-r by omega] at h1 h2
      have hp : 0 ≤ b^r := by positivity
      rw [pow_succ]
      constructor
      · nlinarith only [a.1,mul_le_mul_of_nonneg_right h2 hp]
      · nlinarith only [a.2,mul_le_mul_of_nonneg_right h1 hp]
  have a := aux (L-i) (by omega)
  rw [show L-(L-i) = i by omega] at a
  have hp : b^k ≤ b^(L-i) := pow_le_pow_right₀ hb.le (by omega)
  have hn : 0 ≤ b^(L-i) := by positivity
  constructor
  · by_contra! h
    nlinarith only [a.1,hp,mul_le_mul_of_nonneg_right (show f i ≤ -1 by omega) hn]
  · by_contra! h
    nlinarith only [a.2,hp,mul_le_mul_of_nonneg_right (show 1 ≤ f i-M by omega) hn]

theorem Track.strip (h : Track b q u I d L) (hb : 1 < b) (hq : 0 < q)
    (hd : ∀ j < L, 0 ≤ d j ∧ d j < b)
    (hu : -b^k < u L ∧ u L < q+b^k)
    (hI : -b^k < (b-1)*I (L-k) ∧ (b-1)*I (L-k) < b*q+b^k) :
    (∀ i, i+k ≤ L → 0 ≤ u i ∧ u i ≤ q) ∧
    (∀ i, i+2*k ≤ L → 0 ≤ I i ∧ (b-1)*I i ≤ b*q) := by
  have su : ∀ i, i+k ≤ L → 0 ≤ u i ∧ u i ≤ q := by
    refine reverse_range (M := q) hb ?_ hu
    intro j hj
    obtain ⟨lo,hi⟩ := hd j hj
    rw [h.slope j hj]
    constructor <;> nlinarith
  refine ⟨su,?_⟩
  intro i hi
  have stepI : ∀ j < L-k, b*((b-1)*I j) - (b-1)*(b*q) ≤ (b-1)*I (j+1) ∧
      (b-1)*I (j+1) ≤ b*((b-1)*I j) := by
    intro j hj
    obtain ⟨lo,up⟩ := su j (by omega)
    rw [h.line j (by omega)]
    have hmul : 0 ≤ b*(b-1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left up hmul, mul_nonneg hmul lo]
  obtain ⟨hl,hu'⟩ := reverse_range (f := fun j => (b-1)*I j) (M := b*q) hb stepI hI i (by omega)
  exact ⟨nonneg_of_mul_nonneg_right hl (by omega : 0 < b-1),hu'⟩

/-- A fixed character of the trajectory is confined to a semicircle. -/
theorem Track.arc (h : Track b q u I d L) (hb : 1 < b) (hq : 0 < q)
    (hd : ∀ j < L, 0 ≤ d j ∧ d j < b)
    (hI : ∀ j ≤ L, 0 ≤ I j ∧ (b-1)*I j ≤ b*q)
    (j : ℕ) (hj : j+3 ≤ L) :
    (b = 2 → |4*(I j-3*u j+q*d j)| ≤ q) ∧
    (3 ≤ b → 0 ≤ I j-u j ∧ 2*(I j-u j) ≤ q) := by
  have e := h.line j (by omega)
  constructor
  · intro he
    have e1 := h.line (j+1) (by omega)
    have e2 := h.line (j+2) (by omega)
    have a := h.slope j (by omega)
    have a1 := h.slope (j+1) (by omega)
    obtain ⟨lo,hi⟩ := hI (j+3) hj
    obtain ⟨d0,d1⟩ := hd (j+1) (by omega)
    subst b
    have hl : 0 ≤ q*d (j+1) := mul_nonneg hq.le d0
    have hu : q*d (j+1) ≤ q := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  · intro he
    obtain ⟨lo,hi⟩ := hI (j+1) (by omega)
    have hp : 0 < b := by omega
    constructor
    · exact nonneg_of_mul_nonneg_right (e ▸ lo : 0 ≤ b*(I j-u j)) hp
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [e,hi,mul_le_mul_of_nonneg_right he lo]

private theorem propagation (h : Track b q u I d L)
    (h0 : u 0 = 0 ∧ I 0 = 0) (j : ℕ) (hj : j ≤ L) :
    q ∣ u j ∧ b*q ∣ I j := by
  induction j with
  | zero => simp [h0.1,h0.2]
  | succ j ih =>
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := ih (by omega)
    rw [h.slope j (by omega),h.line j (by omega),hv,hw]
    exact ⟨⟨b*v-d j,by ring⟩,⟨b*w-v,by ring⟩⟩

/-- No nonzero carry can disappear in both coordinates. -/
theorem Track.no_carry (h : Track b q u I d L) (hb : 1 < b) (hq : 0 < q)
    (hu : ∀ j ≤ L, |u j| < 2*q) (h0 : u 0 = 0 ∧ I 0 = 0)
    (hL : u L = 0 ∧ I L = 0) : ∀ j < L, d j = 0 := by
  have hz (i : ℕ) (hi : i ≤ L) : u i = 0 ∧ I i = 0 := by
    induction hi using Nat.decreasingInduction with
    | self => exact hL
    | of_succ j hj ih =>
      have he := h.line j hj
      have eq : I j = u j := sub_eq_zero.mp ((mul_eq_zero.mp
        (he.symm.trans ih.2)).resolve_left (by omega))
      have hd := (propagation h h0 j hj.le).2
      have small := hu j hj.le
      rw [eq] at hd
      have zero : u j = 0 := by
        by_contra hn
        have hp : b*q ≤ |u j| := Int.le_of_dvd (abs_pos.mpr hn) (by
          rcases le_total 0 (u j) with hp | hn'
          · rwa [abs_of_nonneg hp]
          · rw [abs_of_nonpos hn']; exact dvd_neg.mpr hd)
        nlinarith
      exact ⟨zero,eq.trans zero⟩
  intro j hj
  have he := h.slope j hj
  rw [(hz j hj.le).1,(hz (j+1) hj).1] at he
  exact (mul_eq_zero.mp (show q*d j = 0 by omega)).resolve_left hq.ne'


/-- Four tracks with equal sums of both endpoint coordinates have equal
digit sums at each position. -/
theorem digit_sums {v J e w K f z H g : ℕ → ℤ}
    (a : Track b q u I d L) (c : Track b q v J e L)
    (r : Track b q w K f L) (s : Track b q z H g L)
    (hb : 1 < b) (hq : 0 < q)
    (hu : ∀ j ≤ L, 0 < u j ∧ u j < q)
    (hv : ∀ j ≤ L, 0 < v j ∧ v j < q)
    (hw : ∀ j ≤ L, 0 < w j ∧ w j < q)
    (hz : ∀ j ≤ L, 0 < z j ∧ z j < q)
    (h0 : u 0+v 0 = w 0+z 0 ∧ I 0+J 0 = K 0+H 0)
    (hL : u L+v L = w L+z L ∧ I L+J L = K L+H L) :
    ∀ j < L, d j+e j = f j+g j := by
  have ht : Track b q (fun i => u i+v i-(w i+z i))
      (fun i => I i+J i-(K i+H i)) (fun i => d i+e i-(f i+g i)) L := by
    constructor
    · intro i hi
      rw [a.slope i hi,c.slope i hi,r.slope i hi,s.slope i hi]
      ring
    · intro i hi
      rw [a.line i hi,c.line i hi,r.line i hi,s.line i hi]
      ring
  have bd : ∀ i ≤ L, |u i+v i-(w i+z i)| < 2*q := by
    intro i hi
    have h1 := hu i hi
    have h2 := hv i hi
    have h3 := hw i hi
    have h4 := hz i hi
    rw [abs_lt]
    omega
  intro j hj
  exact sub_eq_zero.mp (ht.no_carry hb hq bd
    ⟨sub_eq_zero.mpr h0.1,sub_eq_zero.mpr h0.2⟩
    ⟨sub_eq_zero.mpr hL.1,sub_eq_zero.mpr hL.2⟩ j hj)

/-- Closed expression for the two coordinates modulo q. -/
theorem Track.modular (h : Track b q u I d L) (j : ℕ) (hj : j ≤ L) :
    q ∣ u j-b^j*u 0 ∧ q ∣ I j-b^j*(I 0-j*u 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := ih (by omega)
    rw [h.slope j (by omega),h.line j (by omega),pow_succ,Nat.cast_succ]
    refine ⟨⟨b*v-d j,?_⟩,⟨b*(w-v),?_⟩⟩
    · linear_combination b*hv
    · linear_combination b*hw - b*hv

end RumorOverlap

