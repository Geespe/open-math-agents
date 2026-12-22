import OMAStatements.S_oeis_a159629

-- OEIS A159629. Foundational lemmas through seq_seed_square_lower
-- by @anywheredoor, Left to Solve notes 863398-863400.
-- Uses note #863398
-- Uses note #863399
-- Uses note #863400

namespace OMA.S_oeis_a159629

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

theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

theorem c_eq_zero_iff (n : ℕ) : c n = 0 ↔ n = 0 := by
  constructor
  · intro hn
    obtain ⟨f, hf⟩ := hn ▸ represents_c n
    simpa using hf.symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (c_le ⟨Fin.elim0, by simp⟩)

theorem c_eq_one_iff (n : ℕ) : c n = 1 ↔ ∃ r : ℕ, 0 < r ∧ r ^ 2 = n := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h ▸ represents_c n
    refine ⟨f 0, ?_, ?_⟩
    · by_contra! hz
      have hn : n = 0 := by simpa [Fin.sum_univ_one, Nat.eq_zero_of_le_zero hz] using hf.symm
      have := (c_eq_zero_iff n).mpr hn
      omega
    · simpa [Fin.sum_univ_one] using hf
  · rintro ⟨r, hr, rfl⟩
    have hle : c (r ^ 2) ≤ 1 := c_le ⟨fun _ => r, by simp⟩
    have hne : c (r ^ 2) ≠ 0 := fun h => by
      have := (c_eq_zero_iff (r ^ 2)).mp h
      exact (pow_ne_zero _ (by omega : r ≠ 0)) this
    omega

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : Represents n k) : Represents (4*n) k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : Represents (4*n) k) :
    Represents n k := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

theorem c_four_pow_mul (j n : ℕ) : c (4^j*n) = c n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, c_four_mul, ih]

theorem c_class_unbounded {n : ℕ} (hn : 0 < n) (L : ℕ) :
    ∃ l : ℕ, L < l ∧ c l = c n := by
  refine ⟨4^(L+1)*n, ?_, c_four_pow_mul _ _⟩
  have hp : L+1 ≤ 4^(L+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hm : 4^(L+1) ≤ 4^(L+1)*n := Nat.le_mul_of_pos_right _ hn
  omega


end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629

theorem seq_next_mem (s k : ℕ) :
    seq s k < seq s (k+1) ∧ c (seq s (k+1)) = c (k+2) := by
  rw [seq]
  exact @Nat.sInf_mem {l : ℕ | seq s k < l ∧ c l = c (k+2)}
    (c_class_unbounded (by omega) (seq s k))

theorem seq_next_min {s k l : ℕ} (h : seq s k < l) (hc : c l = c (k+2)) :
    seq s (k+1) ≤ l := by
  rw [seq]
  exact @Nat.sInf_le {l : ℕ | seq s k < l ∧ c l = c (k+2)} l ⟨h, hc⟩

theorem seq_strictMono (s : ℕ) : StrictMono (seq s) :=
  strictMono_nat_of_lt_succ fun k => (seq_next_mem s k).1

theorem seq_seed_mono (k : ℕ) : Monotone fun s => seq s k := by
  induction k with
  | zero => intro a b hab; exact hab
  | succ k ih =>
    intro a b hab
    obtain ⟨hlt, hc⟩ := seq_next_mem b k
    exact seq_next_min ((ih hab).trans_lt hlt) hc

theorem seq_eq_of_eq_later {a b k j : ℕ} (h : seq a k = seq b k) (hkj : k ≤ j) :
    seq a j = seq b j := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [seq, seq, ih]

theorem seq_eventually_eq_iff_square_hit (a b : ℕ) :
    (∃ N : ℕ, ∀ n : ℕ, N < n → seq a (n-1) = seq b (n-1)) ↔
    ∃ k : ℕ, 0 < k ∧ seq a (k^2-1) = seq b (k^2-1) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N+1, by omega, hN _ ?_⟩
    have hpow : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by decide) (N+1)
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k^2, fun n hn => seq_eq_of_eq_later hk (by omega)⟩

theorem seq_color_of_square_seed {m : ℕ} (hm : 0 < m) (k : ℕ) :
    c (seq (m^2) k) = c (k+1) := by
  cases k with
  | zero =>
    have hm' : c (m^2) = 1 := (c_eq_one_iff _).mpr ⟨m, hm, rfl⟩
    have h1 : c 1 = 1 := (c_eq_one_iff _).mpr ⟨1, by decide, by decide⟩
    simpa [seq, h1] using hm'
  | succ k => exact (seq_next_mem _ _).2

theorem seq_square_at_square {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧ r^2 = seq (m^2) (k^2-1) := by
  have hk' : 0 < k^2 := by positivity
  have hc := seq_color_of_square_seed hm (k^2-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2), (c_eq_one_iff _).mpr ⟨k, hk, rfl⟩] at hc
  exact (c_eq_one_iff _).mp hc

theorem seq_linear_barrier {s k j : ℕ} (h : seq s k ≤ 4*(k+1)) (hkj : k ≤ j) :
    seq s j ≤ 4*(j+1) := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact seq_next_min (by omega) (c_four_mul (j+2))

theorem seq_base_upper (k : ℕ) : seq 4 k ≤ 4*(k+1) :=
  seq_linear_barrier (k := 0) (by decide) (Nat.zero_le k)

theorem seq_seed_square_lower (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (m+k-1)^2 ≤ seq (m^2) (k^2-1) := by
  induction k, (show 1 ≤ k by omega) using Nat.le_induction with
  | base => simp [seq]
  | succ k hprev ih =>
    obtain ⟨u, _, hu⟩ := seq_square_at_square hm (k := k) (by omega)

    obtain ⟨v, _, hv⟩ := seq_square_at_square hm (k := k+1) (by omega)
    have hindices : k^2-1 < (k+1)^2-1 := by
      have hp : 0 < k^2 := by positivity
      have hx : k^2 < (k+1)^2 := by gcongr; omega
      omega
    have hstrict := seq_strictMono (m^2) hindices
    rw [← hu, ← hv] at hstrict
    rw [← hu] at ih
    have huv : u < v := by
      by_contra! h
      exact (not_le_of_gt hstrict) (Nat.pow_le_pow_left h 2)
    have hmu : m+k-1 ≤ u := by
      by_contra! h
      have ht : u^2 < (m+k-1)^2 := by gcongr
      exact (not_le_of_gt ht) (ih (by omega))
    rw [← hv]
    exact Nat.pow_le_pow_left (by omega) 2

/-! A one-sided obstruction, independent of either sequence's early values. -/

/-- The word of interior colors between k² and (k+1)² can be read in order
    strictly between r² and (r+1)². Values past 2k+1 are unconstrained
    apart from strict increase, so this is a finite subsequence test. -/
def Fits (k r : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ r^2 ≤ f 0 ∧ f (2*k+1) ≤ (r+1)^2 ∧
    ∀ j ≤ 2*k, 0 < j → c (f j) = c (k^2+j)

theorem above_next_square {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : r^2 ≤ seq (m^2) (k^2-1)) (hno : ¬ Fits k r) :
    (r+2)^2 ≤ seq (m^2) ((k+1)^2-1) := by
  have hp : 0 < k^2 := pow_pos hk _
  have hind : k^2-1+(2*k+1) = (k+1)^2-1 := by
    have he : (k+1)^2 = k^2+2*k+1 := by ring
    omega
  have high : (r+1)^2 < seq (m^2) ((k+1)^2-1) := by
    by_contra! low
    apply hno
    refine ⟨fun j => seq (m^2) (k^2-1+j), ?_, h, ?_, ?_⟩
    · intro i j hij
      exact seq_strictMono _ (Nat.add_lt_add_left hij _)
    · simpa only [hind] using low
    · intro j _ _
      exact (seq_color_of_square_seed hm (k^2-1+j)).trans
        (congrArg c (by omega))
  obtain ⟨q, _, hq⟩ := seq_square_at_square hm (k := k+1) (by omega)
  rw [← hq] at high ⊢
  apply Nat.pow_le_pow_left
  by_contra! small
  exact (not_le_of_gt high) (Nat.pow_le_pow_left (by omega : q ≤ r+1) 2)

/-- A finite range of failed subsequence tests rules out a meeting at
    every earlier positive index, even between square indices. -/
theorem no_meeting_through {K L d m : ℕ} (hK : 0 < K) (hd : 0 < d)
    (hKL : K ≤ L) (hm : 0 < m) (hinit : (2*K+d)^2 ≤ seq (m^2) (K^2-1))
    (hno : ∀ k, K ≤ k → k < L → ¬ Fits k (2*k+d)) :
    ∀ n, 0 < n → n ≤ L^2 → seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  have lower : ∀ k, K ≤ k → k ≤ L → (2*k+d)^2 ≤ seq (m^2) (k^2-1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact hinit
    | succ k hk ih =>
      intro hL
      rw [show 2*(k+1)+d = (2*k+d)+2 by omega]
      exact above_next_square hm (by omega) (ih (by omega)) (hno k hk (by omega))
  have hpos : 0 < L^2 := pow_pos (by omega) _
  have hbig := lower L hKL le_rfl
  have hsmall := seq_base_upper (L^2-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L^2)] at hsmall
  have hgap : 4*L^2 < (2*L+d)^2 := by
    rw [show 4*L^2 = (2*L)^2 by ring]
    gcongr
    omega
  intro n _ hn heq
  have := seq_eq_of_eq_later heq (j := L^2-1) (by omega)
  omega

/-- Once K is known, any seed root at least K+d+1 works. -/
theorem never_meets {K d m : ℕ} (hK : 0 < K) (hd : 0 < d)
    (hm : K+d+1 ≤ m) (hno : ∀ k ≥ K, ¬ Fits k (2*k+d)) :
    ∀ n > 0, seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  have hinit : (2*K+d)^2 ≤ seq (m^2) (K^2-1) :=
    (Nat.pow_le_pow_left (by omega : 2*K+d ≤ m+K-1) 2).trans
      (seq_seed_square_lower m K (by omega) hK)
  intro n hn
  apply no_meeting_through (L := K+n) hK hd (by omega) (by omega) hinit
    (fun k hk _ => hno k hk) n hn
  exact (Nat.le_add_left n K).trans (Nat.le_self_pow (by decide) (K+n))

theorem barrier_disproof
    (hno : ∃ d > 0, ∃ K : ℕ, ∀ k ≥ K, ¬ Fits k (2*k+d)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  rintro hmain
  obtain ⟨d, hd, K, h⟩ := hno
  obtain ⟨N, hN⟩ := hmain (K+1+d+1) (by omega)
  exact never_meets (K := K+1) (by omega) hd le_rfl
    (fun k hk => h k (by omega)) (N+1) (by omega) (hN (N+1) (by omega))

theorem fits_unbounded_of_main (h : type_of% @OMA.S_oeis_a159629.main)
    (d : ℕ) (hd : 0 < d) (K : ℕ) : ∃ k ≥ K, Fits k (2*k+d) := by
  by_contra! hno
  exact barrier_disproof ⟨d, hd, K, hno⟩ h

end OMA.S_oeis_a159629


namespace OMA.S_oeis_a159629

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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem baseScan : scanned 54 4 0 2804 = 782 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem upperScan : scanned 54 576 0 2233 = 783 := by decide +kernel

theorem meeting_at_784 {m : ℕ} (h₁ : 2 ≤ m) (h₂ : m ≤ 24) :
    seq (m^2) 783 = 2809 := by
  have hb : 2808 < seq 4 783 :=
    (from_start 54 4 2804 782 (by decide) (by decide) baseScan).2
  have hu : seq 576 783 ≤ 2809 :=
    (from_start 54 576 2233 783 (by decide) (by decide) upperScan).1
  have hlo : seq 4 783 ≤ seq (m^2) 783 := seq_seed_mono 783 (Nat.pow_le_pow_left h₁ 2)
  have hhi : seq (m^2) 783 ≤ seq 576 783 := seq_seed_mono 783 (Nat.pow_le_pow_left h₂ 2)
  omega

theorem eventual_agreement_to_24 {m n : ℕ} (h₁ : 2 ≤ m) (h₂ : m ≤ 24) (hn : 784 ≤ n) :
    seq (m^2) (n-1) = seq 4 (n-1) := by
  have hb : seq 4 783 = 2809 := meeting_at_784 (m := 2) le_rfl (by decide)
  exact seq_eq_of_eq_later ((meeting_at_784 h₁ h₂).trans hb.symm) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem priorBase : scanned 173 4 0 28219 = 7394 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem prior25 : scanned 173 625 0 28958 = 7394 := by decide +kernel

private theorem scan_end {s i r t : ℕ} (hst : seq s i ≤ t) (hts : t < seq s (i+1))
    (hr : c (t+1) = c (i+2)) (he : r = t+1) : seq s (i+1) = r := by
  have hx := seq_next_min (s := s) (k := i) (l := t+1) (by omega) hr
  omega

theorem base_7396 : seq 4 7395 = 28224 := by
  obtain ⟨hl, hu⟩ := from_start 173 4 28219 7394 (by decide) (by decide) priorBase
  have ha : c 28224 = 1 := (c_eq_one_iff _).mpr ⟨168, by decide, by decide⟩
  have hb : c 7396 = 1 := (c_eq_one_iff _).mpr ⟨86, by decide, by decide⟩
  exact scan_end hl hu (ha.trans hb.symm) rfl

theorem seed_25_7396 : seq 625 7395 = 29584 := by
  obtain ⟨hl, hu⟩ := from_start 173 625 28958 7394 (by decide) (by decide) prior25
  have ha : c 29584 = 1 := (c_eq_one_iff _).mpr ⟨172, by decide, by decide⟩
  have hb : c 7396 = 1 := (c_eq_one_iff _).mpr ⟨86, by decide, by decide⟩
  exact scan_end hl hu (ha.trans hb.symm) rfl

theorem no_meeting_to_7396 {m n : ℕ} (hm : 25 ≤ m) (hn : n ≤ 7396) :
    seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  intro h
  have hl : seq 625 7395 ≤ seq (m^2) 7395 := seq_seed_mono 7395 (Nat.pow_le_pow_left hm 2)
  rw [seq_eq_of_eq_later h (j := 7395) (by omega), base_7396, seed_25_7396] at hl
  omega

/-- Output z separates the base from seed a at input t - 1. At input t, output q
bounds the base from below and seed b from above. Monotonicity covers all intervening seeds. -/
private abbrev FirstCert (a b t z q : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ t ∧ a^2 ≤ z ∧ b^2 ≤ q ∧ z < q ∧ q < 54^2 ∧
  scanned 54 4 0 (z-4) = t-2 ∧ scanned 54 (a^2) 0 (z-a^2) < t-2 ∧
  scanned 54 4 0 (q-1-4) = t-2 ∧ scanned 54 (b^2) 0 (q-b^2) = t-1

private theorem first_of_cert {m n a b t z q : ℕ} (h : FirstCert a b t z q)
    (hl : a ≤ m) (hu : m ≤ b) :
    seq (m^2) (n-1) = seq 4 (n-1) ↔ t ≤ n := by
  obtain ⟨ha, ht, haz, hbq, hzq, hq, hza, hzb, hqa, hqb⟩ := h
  have h₁ : 4 ≤ a^2 := Nat.pow_le_pow_left ha 2
  have h₂ := Nat.pow_le_pow_left hl 2
  have h₃ := Nat.pow_le_pow_left hu 2
  constructor
  · intro he
    by_contra! hn
    have late := seq_eq_of_eq_later he (j := t-2) (by omega)
    have hlow := (from_start 54 4 (z-4) (t-2) (by decide) (by omega) hza).1
    let j := scanned 54 (a^2) 0 (z-a^2)
    have hhigh := (from_start 54 (a^2) (z-a^2) j (by omega) (by omega) rfl).2
    have hj : j+1 ≤ t-2 := hzb
    have mono := (seq_strictMono (a^2)).monotone hj
    have upper : seq (a^2) (t-2) ≤ seq (m^2) (t-2) := seq_seed_mono (t-2) h₂
    omega
  · intro hn
    have hlow := (from_start 54 4 (q-1-4) (t-2) (by decide) (by omega) hqa).2
    rw [show t-2+1 = t-1 by omega] at hlow
    have hhigh := (from_start 54 (b^2) (q-b^2) (t-1) (by omega) (by omega) hqb).1
    have upper : seq (m^2) (t-1) ≤ seq (b^2) (t-1) := seq_seed_mono (t-1) h₃
    have lower : seq 4 (t-1) ≤ seq (m^2) (t-1) := seq_seed_mono (t-1) (h₁.trans h₂)
    have hm : seq (m^2) (t-1) = seq 4 (t-1) := by omega
    exact seq_eq_of_eq_later hm (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert3 : FirstCert 3 4 16 39 49 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert5 : FirstCert 5 6 36 102 121 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert7 : FirstCert 7 7 49 147 169 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert8 : FirstCert 8 13 361 1181 1225 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert14 : FirstCert 14 18 441 1449 1521 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cert19 : FirstCert 19 24 784 2735 2809 := by decide +kernel

/-- First index of agreement for seeds in the range 3 through 24. -/
def firstMeeting (m : ℕ) : ℕ :=
  if m ≤ 4 then 16 else if m ≤ 6 then 36 else if m ≤ 7 then 49 else
  if m ≤ 13 then 361 else if m ≤ 18 then 441 else 784

theorem first_meeting_to_24 {m n : ℕ} (hm : 3 ≤ m) (hu : m ≤ 24) :
    seq (m^2) (n-1) = seq 4 (n-1) ↔ firstMeeting m ≤ n := by
  unfold firstMeeting
  split
  · exact first_of_cert cert3 (by omega) (by omega)
  split
  · exact first_of_cert cert5 (by omega) (by omega)
  split
  · exact first_of_cert cert7 (by omega) (by omega)
  split
  · exact first_of_cert cert8 (by omega) (by omega)
  split
  · exact first_of_cert cert14 (by omega) (by omega)
  · exact first_of_cert cert19 (by omega) (by omega)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
private theorem prior43 : scanned 197 1849 0 36566 = 9407 := by decide +kernel

theorem seed_43_9409 : seq 1849 9408 = 38416 := by
  obtain ⟨hl, hu⟩ := from_start 197 1849 36566 9407 (by decide) (by decide) prior43
  have ha : c 38416 = 1 := (c_eq_one_iff _).mpr ⟨196, by decide, by decide⟩
  have hb : c 9409 = 1 := (c_eq_one_iff _).mpr ⟨97, by decide, by decide⟩
  exact scan_end hl hu (ha.trans hb.symm) rfl

theorem seed_43_never_meets_of_obstruction
    (hno : ∀ k ≥ 97, ¬ Fits k (2*k+1)) (n : ℕ) (hn : 0 < n) :
    seq (43^2) (n-1) ≠ seq 4 (n-1) := by
  have hinit : (2*97+1)^2 ≤ seq (43^2) (97^2-1) := by
    change 38025 ≤ seq 1849 9408
    rw [seed_43_9409]
    decide
  apply no_meeting_through (K := 97) (L := 97+n) (d := 1)
    (by decide) (by decide) (by omega) (by decide) hinit
    (fun k hk _ => hno k hk) n hn
  exact (Nat.le_add_left n 97).trans (Nat.le_self_pow (by decide) (97+n))

end OMA.S_oeis_a159629
