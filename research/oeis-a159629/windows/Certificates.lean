import Foundation
namespace OMA.S_oeis_a159629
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem seed43check : Checkpoint 1 (43^2) (97^2) (196^2) 197 := by decide +kernel

theorem seed43value : seq (43^2) (97^2-1) = 196^2 :=
  jump (k := 1) (r := 43) rfl seed43check


/-- The last term strictly above the line before its first crossing can
    be detected without computing a representation of the next term. -/
private theorem two_sided {s i y b : ℕ} (hs : 1 ≤ s) (hy : s < y) (hb : y < b^2)
    (hc : fastScan b s 0 (y-1-s) = i ∧ fastScan b s 0 (y-s) = i+1) :
    seq s (i+1) = y := by
  simp only [fast_eq] at hc
  have h₁ := (from_start b s (y-1-s) i hs (by omega) hc.1).2
  have h₂ := (from_start b s (y-s) (i+1) hs (by omega) hc.2).1
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem stop25 : seq (25^2) 7390 = 29567 :=
  two_sided (b := 172) (i := 7389) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem stop42 : seq (42^2) 7391 = 29568 :=
  two_sided (b := 172) (i := 7390) (by decide) (by decide) (by decide) (by decide +kernel)

/-- Every seed in this interval has the very same first contact with 4n. -/
theorem first_7392 {m : ℕ} (hl : 25 ≤ m) (hu : m ≤ 42) :
    seq (m^2) 7391 = 29568 ∧ ∀ n : ℕ, 0 < n → n < 7392 → 4*n < seq (m^2) (n-1) := by
  have hlo : 29567 ≤ seq (m^2) 7390 :=
    stop25.ge.trans (seq_seed_mono _ (Nat.pow_le_pow_left hl _))
  have hhi : seq (m^2) 7391 ≤ 29568 :=
    (seq_seed_mono _ (Nat.pow_le_pow_left hu _)).trans stop42.le
  have hs := seq_strictMono (m^2) (show 7390 < 7391 by decide)
  refine ⟨by omega, ?_⟩
  intro n hn hn' 
  by_contra! hx
  have hp := seq_linear_barrier (s := m^2) (k := n-1) (j := 7390) (by omega) (by omega)
  omega

theorem common_tail {m n : ℕ} (hl : 25 ≤ m) (hu : m ≤ 42) (hn : 7392 ≤ n) :
    seq (m^2) (n-1) = seq (25^2) (n-1) :=
  seq_eq_of_eq_later ((first_7392 hl hu).1.trans
    (first_7392 (m := 25) le_rfl (by decide)).1.symm) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_140 : Checkpoint (97^2) (196^2) (140^2) (282^2) 283 := by
  decide +kernel

private theorem root43_140 : seq (43^2) (140^2-1) = 282^2 :=
  jump (k := 97) (r := 196) seed43value check_140

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_174 : Checkpoint (140^2) (282^2) (174^2) (350^2) 351 := by
  decide +kernel

private theorem root43_174 : seq (43^2) (174^2-1) = 350^2 :=
  jump (k := 140) (r := 282) root43_140 check_174

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_202 : Checkpoint (174^2) (350^2) (202^2) (406^2) 407 := by
  decide +kernel

private theorem root43_202 : seq (43^2) (202^2-1) = 406^2 :=
  jump (k := 174) (r := 350) root43_174 check_202

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_228 : Checkpoint (202^2) (406^2) (228^2) (458^2) 459 := by
  decide +kernel

private theorem root43_228 : seq (43^2) (228^2-1) = 458^2 :=
  jump (k := 202) (r := 406) root43_202 check_228

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_251 : Checkpoint (228^2) (458^2) (251^2) (504^2) 505 := by
  decide +kernel

private theorem root43_251 : seq (43^2) (251^2-1) = 504^2 :=
  jump (k := 228) (r := 458) root43_228 check_251

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_272 : Checkpoint (251^2) (504^2) (272^2) (546^2) 547 := by
  decide +kernel

private theorem root43_272 : seq (43^2) (272^2-1) = 546^2 :=
  jump (k := 251) (r := 504) root43_251 check_272

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_292 : Checkpoint (272^2) (546^2) (292^2) (586^2) 587 := by
  decide +kernel

private theorem root43_292 : seq (43^2) (292^2-1) = 586^2 :=
  jump (k := 272) (r := 546) root43_272 check_292

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_311 : Checkpoint (292^2) (586^2) (311^2) (624^2) 625 := by
  decide +kernel

private theorem root43_311 : seq (43^2) (311^2-1) = 624^2 :=
  jump (k := 292) (r := 586) root43_292 check_311

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_329 : Checkpoint (311^2) (624^2) (329^2) (660^2) 661 := by
  decide +kernel

private theorem root43_329 : seq (43^2) (329^2-1) = 660^2 :=
  jump (k := 311) (r := 624) root43_311 check_329

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_346 : Checkpoint (329^2) (660^2) (346^2) (694^2) 695 := by
  decide +kernel

private theorem root43_346 : seq (43^2) (346^2-1) = 694^2 :=
  jump (k := 329) (r := 660) root43_329 check_346

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_362 : Checkpoint (346^2) (694^2) (362^2) (726^2) 727 := by
  decide +kernel

private theorem root43_362 : seq (43^2) (362^2-1) = 726^2 :=
  jump (k := 346) (r := 694) root43_346 check_362

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_377 : Checkpoint (362^2) (726^2) (377^2) (756^2) 757 := by
  decide +kernel

private theorem root43_377 : seq (43^2) (377^2-1) = 756^2 :=
  jump (k := 362) (r := 726) root43_362 check_377

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem check_381 : Checkpoint (377^2) (756^2) (381^2) (764^2) 765 := by
  decide +kernel

theorem root43_381 : seq (43^2) (381^2-1) = 764^2 :=
  jump (k := 377) (r := 756) root43_377 check_381

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.common_tail
#print axioms OMA.S_oeis_a159629.first_7392
#print axioms OMA.S_oeis_a159629.root43_381



