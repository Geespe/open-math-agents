import Foundation
namespace OMA.S_oeis_a159629
namespace Cutoffs
-- The scan through jump is reproduced from Certificates.lean.
-- Finite scan adapted from @Geespe's A159629 boundary certificates.
private def Represents (n k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, ∑ i, (f i) ^ 2 = n

private theorem represents_four (n : ℕ) : Represents n 4 := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : Represents n (c n) := by
  exact @Nat.sInf_mem {k : ℕ | Represents n k} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : Represents n k) : c n ≤ k :=
  Nat.sInf_le h

private theorem represents_succ (n k : ℕ) : Represents n (k+1) ↔
    ∃ a b : ℕ, a^2+b=n ∧ Represents b k := by
  constructor
  · rintro ⟨f, hf⟩
    rw [Fin.sum_univ_succ] at hf
    exact ⟨f 0, _, hf, (fun i => f i.succ), rfl⟩
  · rintro ⟨a, b, he, f, hf⟩
    refine ⟨Fin.cons a f, ?_⟩
    simpa [Fin.sum_univ_succ, hf] using he

private def expandSquares (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => expandSquares v b ||| (v <<< (b*b))

private theorem expand_spec (v b n : ℕ) :
    (expandSquares v b).testBit n = true ↔
      ∃ i < b, ∃ j, i^2+j=n ∧ v.testBit j = true := by
  induction b with
  | zero => simp [expandSquares]
  | succ b ih =>
    rw [expandSquares, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, ← pow_two]
    constructor
    · rintro (⟨i, hi, d⟩ | ⟨hi, hj⟩)
      · exact ⟨i, by omega, d⟩
      · exact ⟨b, by omega, n-b^2, by omega, hj⟩
    · rintro ⟨i, hi, j, he, hj⟩
      rcases (show i < b ∨ i = b by omega) with h | rfl
      · exact Or.inl ⟨i, h, j, he, hj⟩
      · right
        subst n
        simpa using hj

/-- Bit n of this mask records whether n is a sum of k squares of numbers below b. -/
private def bits (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => expandSquares (bits b k) b

private theorem bits_spec (b k n : ℕ) (hn : n < b^2) :
    (bits b k).testBit n = true ↔ Represents n k := by
  induction k generalizing n with
  | zero =>
    rw [bits, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp⟩
    · rintro ⟨f, hf⟩; simpa using hf.symm
  | succ k ih =>
    rw [bits, expand_spec, represents_succ]
    constructor
    · rintro ⟨i, _, j, he, hj⟩
      exact ⟨i, j, he, (ih j (by omega)).mp hj⟩
    · rintro ⟨i, j, he, hj⟩
      have hi : i < b := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      exact ⟨i, hi, j, he, (ih j (by omega)).mpr hj⟩

private def label (u v w n : ℕ) : ℕ :=
  if u.testBit n then 1 else if v.testBit n then 2 else if w.testBit n then 3 else 4

private theorem label_spec (b n : ℕ) (hn : 0 < n) (hl : n < b^2) :
    label (bits b 1) (bits b 2) (bits b 3) n = c n := by
  have h1 : c n ≠ 0 := fun h => by have := (c_eq_zero_iff n).mp h; omega
  have h2 := c_le_four n
  have ha (k : ℕ) : (bits b k).testBit n = true → c n ≤ k :=
    fun h => c_le ((bits_spec b k n hl).mp h)
  have hb (k : ℕ) : ¬ ((bits b k).testBit n = true) → c n ≠ k :=
    fun h h' => h ((bits_spec b k n hl).mpr (h' ▸ represents_c n))
  unfold label
  split
  · next h => have := ha 1 h; omega
  · next h =>
    have := hb 1 h
    split
    · next h => have := ha 2 h; omega
    · next h =>
      have := hb 2 h
      split
      · next h => have := ha 3 h; omega
      · next h => have := hb 3 h; omega

/-- Given that input index i has been reached by output y, scan the next l outputs.
Return the last zero-based input index matched. The three masks represent sums of
one, two and three squares. -/
private def scan (u v w y i : ℕ) : ℕ → ℕ
  | 0 => i
  | l+1 =>
    if label u v w (y+1) == label u v w (i+2) then
      scan u v w (y+1) (i+1) l
    else
      scan u v w (y+1) i l

private def scanned (b y i l : ℕ) := scan (bits b 1) (bits b 2) (bits b 3) y i l
private theorem scanned_spec (b s y i l : ℕ) (hb : y+l < b^2)
    (hi : i+1 ≤ y) (ha : seq s i ≤ y) (hc : y < seq s (i+1)) :
    seq s (scanned b y i l) ≤ y+l ∧ y+l < seq s ((scanned b y i l)+1) := by
  unfold scanned
  induction l generalizing y i with
  | zero => simpa [scan] using And.intro ha hc
  | succ l ih =>
    rw [scan, label_spec b (y+1) (by omega) (by omega),
        label_spec b (i+2) (by omega) (by omega)]
    simp only [beq_iff_eq]
    rw [show y+(l+1) = (y+1)+l by omega]
    split
    · next h =>
      have hx := seq_next_min (s := s) (k := i) (l := y+1) (by omega) h
      have hy := (seq_next_mem s (i+1)).1
      exact ih (y+1) (i+1) (by omega) (by omega) hx (by omega)
    · next h =>
      have hx : y+1 ≠ seq s (i+1) := fun e => h (by rw [e]; exact (seq_next_mem s i).2)
      exact ih (y+1) i (by omega) (by omega) (by omega) (by omega)

private theorem from_start (b s l i : ℕ) (hs : 1 ≤ s) (hb : s+l < b^2)
    (h : scanned b s 0 l = i) :
    seq s i ≤ s+l ∧ s+l < seq s (i+1) := by
  rw [← h]
  exact scanned_spec b s s 0 l hb hs le_rfl (seq_next_mem s 0).1
private theorem scan_end {s i r t : ℕ} (hst : seq s i ≤ t) (hts : t < seq s (i+1))
    (hr : c (t+1) = c (i+2)) (he : r = t+1) : seq s (i+1) = r := by
  have hx := seq_next_min (s := s) (k := i) (l := t+1) (by omega) hr
  omega

private def crop (a n : ℕ) : ℕ := (a >>> n) % (2^512)

private def micro (u v w a b c x j : ℕ) : ℕ → ℕ
  | 0 => j
  | l+1 => if label u v w x == label a b c j then
      micro u v w a b c (x+1) (j+1) l
    else micro u v w a b c (x+1) j l

private def shortScan (u v w y i l : ℕ) : ℕ :=
  i + micro (crop u (y+1)) (crop v (y+1)) (crop w (y+1))
    (crop u (i+2)) (crop v (i+2)) (crop w (i+2)) 0 0 l

private def longScan (u v w y i rem : ℕ) : ℕ → ℕ
  | 0 => shortScan u v w y i rem
  | n+1 => longScan u v w (y+512) (shortScan u v w y i 512) rem n

private def fastScan (b y i l : ℕ) : ℕ :=
  longScan (bits b 1) (bits b 2) (bits b 3) y i (l%512) (l/512)

private theorem crop_eq (u v w n i : ℕ) (hi : i < 512) :
    label (crop u n) (crop v n) (crop w n) i = label u v w (n+i) := by
  simp only [label, crop, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hi]

private theorem micro_eq (u v w y i x j l : ℕ) (h : j ≤ x) (hl : x+l ≤ 512) :
    i + micro (crop u (y+1)) (crop v (y+1)) (crop w (y+1))
      (crop u (i+2)) (crop v (i+2)) (crop w (i+2)) x j l =
    scan u v w (y+x) (i+j) l := by
  induction l generalizing x j with
  | zero => rfl
  | succ l ih =>
    rw [micro, scan, crop_eq _ _ _ _ x (by omega), crop_eq _ _ _ _ j (by omega),
        show y+1+x=y+x+1 by omega, show i+2+j=i+j+2 by omega]
    split
    · simpa only [Nat.add_assoc] using ih (x+1) (j+1) (by omega) (by omega)
    · simpa only [Nat.add_assoc] using ih (x+1) j (by omega) (by omega)

private theorem short_eq (u v w y i l : ℕ) (hl : l ≤ 512) :
    shortScan u v w y i l = scan u v w y i l :=
  micro_eq u v w y i 0 0 l le_rfl (by omega)

private theorem scan_add (u v w y i a b : ℕ) :
    scan u v w y i (a+b) = scan u v w (y+a) (scan u v w y i a) b := by
  induction a generalizing y i with
  | zero => simp [scan]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega, scan, scan]
    split
    · rw [ih, show y+1+a=y+(a+1) by omega]
    · rw [ih, show y+1+a=y+(a+1) by omega]

private theorem long_eq (u v w y i rem n : ℕ) (hr : rem ≤ 512) :
    longScan u v w y i rem n = scan u v w y i (512*n+rem) := by
  induction n generalizing y i with
  | zero => simpa only [longScan, Nat.mul_zero, Nat.zero_add] using short_eq _ _ _ _ _ _ hr
  | succ n ih =>
    rw [longScan, short_eq _ _ _ _ _ _ le_rfl, ih, ← scan_add,
        show 512 + (512*n+rem) = 512*(n+1)+rem by omega]

private theorem fast_eq (b y i l : ℕ) : fastScan b y i l = scanned b y i l := by
  unfold fastScan scanned
  rw [long_eq _ _ _ _ _ _ _ (by omega), show 512*(l/512)+l%512=l by omega]

private abbrev Checkpoint (t z T Z b : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ z ∧ z < Z ∧ 2 ≤ T ∧ Z < b^2 ∧
    fastScan b z (t-1) (Z-1-z) = T-2

private theorem jump {s k r K R : ℕ} (h : seq s (k^2-1) = r^2)
    (hc : Checkpoint (k^2) (r^2) (K^2) (R^2) (R+1)) :
    seq s (K^2-1) = R^2 := by
  obtain ⟨ht, htz, hlt, hT, hb, he⟩ := hc
  rw [fast_eq] at he
  have hg := (seq_next_mem s (k^2-1)).1
  have hn := scanned_spec (R+1) s (r^2) (k^2-1) (R^2-1-r^2)
    (by omega) (by omega) h.le (by omega)
  rw [he, show r^2 + (R^2-1-r^2)=R^2-1 by omega] at hn
  have hK : 0 < K := by by_contra! hx; rw [show K=0 by omega] at hT; norm_num at hT
  have hR : 0 < R := by by_contra! hx; rw [show R=0 by omega] at hlt; norm_num at hlt
  have hr : c (R^2-1+1) = c (K^2-2+2) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ R^2), Nat.sub_add_cancel hT,
       (c_eq_one_iff _).mpr ⟨R, hR, rfl⟩, (c_eq_one_iff _).mpr ⟨K, hK, rfl⟩]
  rw [show K^2-1=K^2-2+1 by omega]
  exact scan_end hn.1 hn.2 hr (by omega)

/-- All arguments are one-based except the scan's internal counter. -/
private def Audit (a b t r z : ℕ) : Prop :=
  Checkpoint 1 4 (t^2) (r^2) (r+1) ∧
  Checkpoint 1 (b^2) (t^2) (r^2) (r+1) ∧
  1 ≤ a^2 ∧ a^2 ≤ z ∧ 4 ≤ z ∧ z < r^2 ∧ 2 ≤ t^2 ∧
  t^2-2 ≤ fastScan (r+1) 4 0 (z-4) ∧ fastScan (r+1) (a^2) 0 (z-a^2) < t^2-2

private instance (a b t r z : ℕ) : Decidable (Audit a b t r z) := by
  unfold Audit Checkpoint
  infer_instance

/-- Exact first agreement, including a proof that every earlier input differs. -/
def FirstAt (m n : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → (seq (m^2) (j-1) = seq 4 (j-1) ↔ n ≤ j)

private theorem audit_ok {a b t r z m : ℕ} (hl : a ≤ m) (hu : m ≤ b)
    (ha : 2 ≤ a) (h : Audit a b t r z) : FirstAt m (t^2) := by
  obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have x : seq 4 (t^2-1) = r^2 := jump (k:=1) (r:=2) rfl u
  have y : seq (b^2) (t^2-1) = r^2 := jump (k:=1) (r:=b) rfl v
  have meet : seq (m^2) (t^2-1) = seq 4 (t^2-1) := by
    refine le_antisymm ?_ (seq_seed_mono _ (Nat.pow_le_pow_left (show 2 ≤ m by omega) 2))
    exact (seq_seed_mono _ (Nat.pow_le_pow_left hu 2)).trans (y.trans x.symm).le
  rw [fast_eq] at h₆ h₇
  have hz : z < (r+1)^2 := h₄.trans_le (Nat.pow_le_pow_left (Nat.le_succ r) 2)
  have w := (from_start (r+1) 4 (z-4) _ (by decide) (by omega) rfl).1
  have w' := (from_start (r+1) (a^2) (z-a^2) _ h₁ (by omega) rfl).2
  have l : seq 4 (t^2-2) ≤ z :=
    ((seq_strictMono 4).monotone h₆).trans (w.trans (by omega))
  have g : z < seq (m^2) (t^2-2) := by
    have z' : z < seq (a^2) (t^2-2) :=
      lt_of_le_of_lt (by omega : z ≤ a^2+(z-a^2))
        (w'.trans_le ((seq_strictMono _).monotone h₇))
    exact z'.trans_le (seq_seed_mono _ (Nat.pow_le_pow_left hl 2))
  intro j hj
  constructor
  · intro e
    by_contra! hj'
    exact (ne_of_gt (l.trans_lt g)) (seq_eq_of_eq_later e (by omega))
  · intro hj'
    exact seq_eq_of_eq_later meet (by omega)

def firstIndex (m : ℕ) : ℕ :=
  if m ≤ 4 then 16 else if m ≤ 6 then 36 else if m ≤ 7 then 49
  else if m ≤ 13 then 361 else if m ≤ 18 then 441 else 784

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem first_through_24 {m : ℕ} (ha : 2 < m) (hb : m ≤ 24) :
    FirstAt m (firstIndex m) := by
  unfold firstIndex
  split
  · exact audit_ok (a:=3) (b:=4) (t:=4) (r:=7) (z:=39) ha (by omega) (by decide) (by decide +kernel)
  split
  · exact audit_ok (a:=5) (b:=6) (t:=6) (r:=11) (z:=102) (by omega) (by omega) (by decide) (by decide +kernel)
  split
  · exact audit_ok (a:=7) (b:=7) (t:=7) (r:=13) (z:=147) (by omega) (by omega) (by decide) (by decide +kernel)
  split
  · exact audit_ok (a:=8) (b:=13) (t:=19) (r:=35) (z:=1181) (by omega) (by omega) (by decide) (by decide +kernel)
  split
  · exact audit_ok (a:=14) (b:=18) (t:=21) (r:=39) (z:=1449) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact audit_ok (a:=19) (b:=24) (t:=28) (r:=53) (z:=2735) (by omega) hb (by decide) (by decide +kernel)

theorem least_cutoff {m : ℕ} (ha : 2 < m) (hb : m ≤ 24) (N : ℕ) :
    (∀ n : ℕ, N < n → seq (m^2) (n-1) = seq 4 (n-1)) ↔ firstIndex m - 1 ≤ N := by
  have h := first_through_24 ha hb
  constructor
  · intro e
    have := (h (N+1) (by omega)).mp (e _ (by omega))
    omega
  · exact fun hN n hn => (h n (by omega)).mpr (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 13000000 in
theorem base86 : seq 4 (86^2-1) = 168^2 :=
  jump (k:=1) (r:=2) rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 13000000 in
theorem seed25_86 : seq (25^2) (86^2-1) = 172^2 :=
  jump (k:=1) (r:=25) rfl (by decide +kernel)

theorem distinct_through_86 {m n : ℕ} (hm : 25 ≤ m) (hn : n ≤ 86^2) :
    seq 4 (n-1) < seq (m^2) (n-1) := by
  have he : seq 4 (n-1) < seq (25^2) (n-1) := by
    refine lt_of_le_of_ne (seq_seed_mono _ (by decide : 4 ≤ 25^2)) ?_
    intro h
    have hh := seq_eq_of_eq_later h (by omega : n-1 ≤ 86^2-1)
    rw [base86, seed25_86] at hh
    exact absurd hh (by decide)
  exact he.trans_le (seq_seed_mono _ (Nat.pow_le_pow_left hm 2))

end Cutoffs
end OMA.S_oeis_a159629

#print axioms OMA.S_oeis_a159629.Cutoffs.least_cutoff
#print axioms OMA.S_oeis_a159629.Cutoffs.distinct_through_86


