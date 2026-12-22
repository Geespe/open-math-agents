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

/-- Output square root for seed root m at one-based index k². -/
noncomputable def rootAt (m k : ℕ) : ℕ := (seq (m^2) (k^2-1)).sqrt

theorem root_sq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (rootAt m k)^2 = seq (m^2) (k^2-1) := by
  obtain ⟨u, _, hu⟩ := seq_square_at_square hm hk
  unfold rootAt
  rw [← hu]
  simp [pow_two]

/-- An increasing match up to and including the next square, from
    above a² to at most b². Only a finite interval is tested. -/
def Reach (k a b : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, a^2 ≤ f (k^2-1) ∧ f ((k+1)^2-1) ≤ b^2 ∧
    ∀ i, k^2-1 ≤ i → i < (k+1)^2-1 →
      f i < f (i+1) ∧ c (f (i+1)) = c (i+2)

theorem reach_weaken {k a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b')
    (h : Reach k a b) : Reach k a' b' := by
  obtain ⟨f, h₁, h₂, hf⟩ := h
  exact ⟨f, (Nat.pow_le_pow_left ha 2).trans h₁,
    h₂.trans (Nat.pow_le_pow_left hb 2), hf⟩

theorem reach_walk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Reach k (rootAt m k) (rootAt m (k+1)) :=
  ⟨seq (m^2), (root_sq hm hk).le, (root_sq hm (by omega)).ge,
    fun i _ _ => seq_next_mem _ i⟩

private theorem unsquare {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h'
  have hx : b^2 < a^2 := by gcongr
  omega

theorem reach_from_walk {m k b : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Reach k (rootAt m k) b ↔ rootAt m (k+1) ≤ b := by
  constructor
  · rintro ⟨f, h₁, h₂, hf⟩
    rw [root_sq hm hk] at h₁
    have hh : ∀ i, k^2-1 ≤ i → i ≤ (k+1)^2-1 → seq (m^2) i ≤ f i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => h₁
      | succ i hi ih =>
        intro hle
        obtain ⟨hi', hc⟩ := hf i hi (by omega)
        exact seq_next_min ((ih (by omega)).trans_lt hi') hc
    apply unsquare
    rw [root_sq hm (by omega : 0 < k+1)]
    have hle := Nat.pow_le_pow_left (by omega : k ≤ k+1) 2
    exact (hh _ (by omega) le_rfl).trans h₂
  · intro h
    exact reach_weaken le_rfl h (reach_walk hm hk)

noncomputable def stepRoot (k a : ℕ) : ℕ := sInf {b | Reach k a b}

theorem reach_iff {k a b : ℕ} (hk : 0 < k) :
    Reach k a b ↔ stepRoot k a ≤ b := by
  constructor
  · exact fun h => @Nat.sInf_le {b | Reach k a b} b h
  · intro h
    have hr : a ≤ rootAt (a+1) k := by
      apply unsquare
      rw [root_sq (by omega : 0 < a+1) hk]
      exact (Nat.pow_le_pow_left (by omega : a ≤ a+1+k-1) 2).trans
        (seq_seed_square_lower (a+1) k (by omega) hk)
    have he : ∃ b, Reach k a b :=
      ⟨_, reach_weaken hr le_rfl (reach_walk (by omega : 0 < a+1) hk)⟩
    exact reach_weaken le_rfl h (@Nat.sInf_mem {b | Reach k a b} he)

theorem step_walk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    stepRoot k (rootAt m k) = rootAt m (k+1) :=
  le_antisymm ((reach_iff hk).mp (reach_walk hm hk))
    ((reach_from_walk hm hk).mp ((reach_iff hk).mpr le_rfl))

theorem step_mono {k : ℕ} (hk : 0 < k) : Monotone (stepRoot k) := by
  intro a b hab
  exact (reach_iff hk).mp (reach_weaken hab le_rfl ((reach_iff hk).mpr le_rfl))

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



/-- A threshold r at square k separates words ending below s from those
    ending at or above s. Reach tests only finitely many labels. -/
def Boundary (k r s : ℕ) : Prop :=
  Reach k (r-1) (s-1) ∧ ¬ Reach k r (s-1)

theorem boundary_iff {k r s : ℕ} (hk : 0 < k) (hr : 0 < r) (hs : 0 < s) :
    Boundary k r s ↔ ∀ x, stepRoot k x < s ↔ x < r := by
  rw [Boundary, reach_iff hk, reach_iff hk]
  constructor
  · rintro ⟨lo, hi⟩ x
    constructor
    · intro h
      by_contra! he
      have := step_mono hk he
      omega
    · intro h
      have := step_mono hk (show x ≤ r-1 by omega)
      omega
  · intro h
    have := (h (r-1)).mpr (by omega)
    have := (h r).mp
    omega

theorem follows_boundary {K L m : ℕ} (hk : 0 < K) (hm : 0 < m) (hL : K ≤ L)
    (t : ℕ → ℕ) (ht : ∀ k, K ≤ k → k ≤ L → 0 < t k)
    (h : ∀ k, K ≤ k → k < L → Boundary k (t k) (t (k+1))) :
    rootAt m L < t L ↔ rootAt m K < t K := by
  have aux : ∀ k, K ≤ k → k ≤ L → (rootAt m k < t k ↔ rootAt m K < t K) := by
    intro k hK
    induction k, hK using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ k hK ih =>
      intro hl
      have hp : 0 < k := by omega
      rw [← step_walk hm hp]
      exact ((boundary_iff hp (ht k hK (by omega)) (ht (k+1) (by omega) hl)).mp
        (h k hK (by omega)) _).trans (ih (by omega))
  exact aux _ hL le_rfl

private theorem root_lo {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    m+k-1 ≤ rootAt m k := by
  apply unsquare
  rw [root_sq hm hk]
  exact seq_seed_square_lower m k hm hk

private theorem root_mono {m n : ℕ} (hm : m ≤ n) (k : ℕ) :
    rootAt m k ≤ rootAt n k :=
  Nat.sqrt_le_sqrt (seq_seed_mono _ (Nat.pow_le_pow_left hm 2))

private theorem start₂ : rootAt 2 86 = 168 := by
  change (seq 4 7395).sqrt = _
  rw [base_7396, show 28224 = 168*168 by decide, Nat.sqrt_eq]

private theorem start₂₅ : rootAt 25 86 = 172 := by
  change (seq 625 7395).sqrt = _
  rw [seed_25_7396, show 29584 = 172*172 by decide, Nat.sqrt_eq]

private theorem short₂₅ (k : ℕ) (hk : 86 ≤ k) : rootAt 25 k ≤ 2*k := by
  apply unsquare
  rw [root_sq (by decide : 0 < 25) (by omega), show (2*k)^2 = 4*k^2 by ring]
  have hp := Nat.pow_le_pow_left hk 2
  have hh := seq_linear_barrier (s := 625) (k := 7395)
    (by rw [seed_25_7396]) (j := k^2-1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k^2)] at hh

/-- Any finite string of boundaries separates *all* the seeds at the
    first open seed, at every earlier index including nonsquare ones. -/
theorem finite_boundary {L : ℕ} (hl : 86 ≤ L) (t : ℕ → ℕ)
    (h₀ : 169 ≤ t 86 ∧ t 86 ≤ 172)
    (ht : ∀ k, 86 ≤ k → k ≤ L → 0 < t k)
    (h : ∀ k, 86 ≤ k → k < L → Boundary k (t k) (t (k+1)))
    (m : ℕ) (hm : 25 ≤ m) (j : ℕ) (hj : j < L^2) :
    seq (m^2) j ≠ seq 4 j := by
  have ha := follows_boundary (m := 2) (by decide) (by decide) hl t ht h
  have hb := follows_boundary (m := 25) (by decide) (by decide) hl t ht h
  rw [start₂] at ha
  rw [start₂₅] at hb
  intro he
  have eq : rootAt m L = rootAt 2 L :=
    congrArg Nat.sqrt (seq_eq_of_eq_later he (j := L^2-1) (by omega))
  have := root_mono hm L
  omega

private noncomputable def steps (k r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => steps (k+1) (stepRoot k r) n

private theorem steps_walk {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    steps k (rootAt m k) n = rootAt m (k+n) := by
  induction n generalizing k with
  | zero => simp [steps]
  | succ n ih => rw [steps, step_walk hm hk, ih (by omega), show k+1+n=k+(n+1) by omega]

private theorem steps_mono {k r s : ℕ} (hk : 0 < k) (h : r ≤ s) (n : ℕ) :
    steps k r n ≤ steps k s n := by
  induction n generalizing k r s with
  | zero => exact h
  | succ n ih => exact ih (k := k+1) (by omega) (step_mono hk h)

private def Ahead (k r : ℕ) : Prop := ∀ n, rootAt 2 (k+n) < steps k r n

private theorem ahead_next {k r : ℕ} (hk : 0 < k) :
    Ahead k r ↔ Ahead (k+1) (stepRoot k r) := by
  constructor
  · intro h n
    rw [show k+1+n=k+(n+1) by omega]
    exact h (n+1)
  · intro h n
    cases n with
    | zero =>
      change rootAt 2 k < r
      by_contra! he
      have hl := step_mono hk he
      rw [step_walk (by decide : 0 < 2) hk] at hl
      exact Nat.not_lt_of_ge hl (h 0)
    | succ n =>
      rw [steps, show k+(n+1)=k+1+n by omega]
      exact h n

/-- No forward walk occurs in the criterion. Its finite label tests
    may vary with k, but their starting threshold has only four options. -/
def NarrowBoundary : Prop :=
  ∃ t : ℕ → ℕ, 169 ≤ t 86 ∧ t 86 ≤ 172 ∧
    ∀ k ≥ 86, k+2 ≤ t k ∧ t k ≤ 2*k ∧ Boundary k (t k) (t (k+1))

theorem narrow_boundary_iff :
    NarrowBoundary ↔ ∀ j, seq 625 j ≠ seq 4 j := by
  constructor
  · rintro ⟨t, hlo, hhi, ht⟩ j
    apply finite_boundary (L := j+86) (by omega) t ⟨hlo, hhi⟩
      (fun k hk _ => by have := (ht k hk).1; omega)
      (fun k hk _ => (ht k hk).2.2) 25 le_rfl j
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (j+86)
    omega
  · intro hn
    have hgap (k : ℕ) (hk : 0 < k) : rootAt 2 k < rootAt 25 k := by
      have hle := root_mono (by decide : 2 ≤ 25) k
      by_contra! hf
      have eq : rootAt 25 k = rootAt 2 k := by omega
      apply hn (k^2-1)
      exact (root_sq (by decide : 0 < 25) hk).symm.trans
        ((congrArg (fun a : ℕ => a^2) eq).trans (root_sq (by decide : 0 < 2) hk))
    let t (k : ℕ) := sInf {r : ℕ | Ahead k r}
    have hgood (k : ℕ) (hk : 0 < k) : Ahead k (rootAt 25 k) := by
      intro n
      rw [steps_walk hk (by decide)]
      exact hgap _ (by omega)
    have htc (k : ℕ) (hk : 0 < k) (r : ℕ) : t k ≤ r ↔ Ahead k r := by
      constructor
      · intro h n
        have hx : Ahead k (t k) := @Nat.sInf_mem {r | Ahead k r} ⟨_, hgood k hk⟩
        exact (hx n).trans_le (steps_mono hk h n)
      · intro h
        exact @Nat.sInf_le {r | Ahead k r} _ h
    have range' (k : ℕ) (hk : 0 < k) : rootAt 2 k < t k ∧ t k ≤ rootAt 25 k :=
      ⟨(htc k hk _).mp le_rfl 0, (htc k hk _).mpr (hgood k hk)⟩
    have h₀ := range' 86 (by decide)
    rw [start₂, start₂₅] at h₀
    refine ⟨t, by omega, by omega, ?_⟩
    intro k hk
    have hp : 0 < k := by omega
    have hp' : 0 < k+1 := by omega
    have h₁ := range' k hp
    have h₂ := range' (k+1) hp'
    have h₃ := root_lo (by decide : 0 < 2) hp
    refine ⟨by omega, h₁.2.trans (short₂₅ k hk), (boundary_iff hp (by omega) (by omega)).mpr ?_⟩
    intro x
    have hh := (htc k hp x).trans ((ahead_next hp).trans (htc (k+1) hp' _).symm)
    omega

theorem separated_by_words
    (h₁ : ∀ k ≥ 86, ¬ Reach k (2*k) (2*k+1))
    (h₂ : ∀ k ≥ 86, Reach k (2*k-1) (2*k+1)) :
    ∀ m ≥ 25, ∀ j, seq (m^2) j ≠ seq 4 j := by
  intro m hm j
  refine finite_boundary (L := j+86) (by omega) (fun k => 2*k)
    (by decide) (fun k hk _ => by omega) ?_ m hm j ?_
  · intro k hk _
    rw [Boundary, show 2*(k+1)-1 = 2*k+1 by omega]
    exact ⟨h₂ k hk, h₁ k hk⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) (j+86)
    omega

theorem refute_of_narrow_boundary (h : NarrowBoundary) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro hf
  obtain ⟨N, hN⟩ := hf 25 (by decide)
  exact narrow_boundary_iff.mp h N (hN (N+1) (by omega))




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
private theorem c4_106 : Checkpoint (86^2) (168^2) (106^2) (208^2) 209 :=
  by decide +kernel

private theorem t4_106 : seq 4 (106^2-1) = 208^2 :=
  jump (k := 86) (r := 168) base_7396 c4_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_123 : Checkpoint (106^2) (208^2) (123^2) (242^2) 243 :=
  by decide +kernel

private theorem t4_123 : seq 4 (123^2-1) = 242^2 :=
  jump (k := 106) (r := 208) t4_106 c4_123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_138 : Checkpoint (123^2) (242^2) (138^2) (272^2) 273 :=
  by decide +kernel

private theorem t4_138 : seq 4 (138^2-1) = 272^2 :=
  jump (k := 123) (r := 242) t4_123 c4_138

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_151 : Checkpoint (138^2) (272^2) (151^2) (298^2) 299 :=
  by decide +kernel

private theorem t4_151 : seq 4 (151^2-1) = 298^2 :=
  jump (k := 138) (r := 272) t4_138 c4_151

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_163 : Checkpoint (151^2) (298^2) (163^2) (322^2) 323 :=
  by decide +kernel

private theorem t4_163 : seq 4 (163^2-1) = 322^2 :=
  jump (k := 151) (r := 298) t4_151 c4_163

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_174 : Checkpoint (163^2) (322^2) (174^2) (344^2) 345 :=
  by decide +kernel

private theorem t4_174 : seq 4 (174^2-1) = 344^2 :=
  jump (k := 163) (r := 322) t4_163 c4_174

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_185 : Checkpoint (174^2) (344^2) (185^2) (366^2) 367 :=
  by decide +kernel

private theorem t4_185 : seq 4 (185^2-1) = 366^2 :=
  jump (k := 174) (r := 344) t4_174 c4_185

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_195 : Checkpoint (185^2) (366^2) (195^2) (386^2) 387 :=
  by decide +kernel

private theorem t4_195 : seq 4 (195^2-1) = 386^2 :=
  jump (k := 185) (r := 366) t4_185 c4_195

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_205 : Checkpoint (195^2) (386^2) (205^2) (406^2) 407 :=
  by decide +kernel

private theorem t4_205 : seq 4 (205^2-1) = 406^2 :=
  jump (k := 195) (r := 386) t4_195 c4_205

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_214 : Checkpoint (205^2) (406^2) (214^2) (424^2) 425 :=
  by decide +kernel

private theorem t4_214 : seq 4 (214^2-1) = 424^2 :=
  jump (k := 205) (r := 406) t4_205 c4_214

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_223 : Checkpoint (214^2) (424^2) (223^2) (442^2) 443 :=
  by decide +kernel

private theorem t4_223 : seq 4 (223^2-1) = 442^2 :=
  jump (k := 214) (r := 424) t4_214 c4_223

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_231 : Checkpoint (223^2) (442^2) (231^2) (458^2) 459 :=
  by decide +kernel

private theorem t4_231 : seq 4 (231^2-1) = 458^2 :=
  jump (k := 223) (r := 442) t4_223 c4_231

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_239 : Checkpoint (231^2) (458^2) (239^2) (474^2) 475 :=
  by decide +kernel

private theorem t4_239 : seq 4 (239^2-1) = 474^2 :=
  jump (k := 231) (r := 458) t4_231 c4_239

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_247 : Checkpoint (239^2) (474^2) (247^2) (490^2) 491 :=
  by decide +kernel

private theorem t4_247 : seq 4 (247^2-1) = 490^2 :=
  jump (k := 239) (r := 474) t4_239 c4_247

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_254 : Checkpoint (247^2) (490^2) (254^2) (504^2) 505 :=
  by decide +kernel

private theorem t4_254 : seq 4 (254^2-1) = 504^2 :=
  jump (k := 247) (r := 490) t4_247 c4_254

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_261 : Checkpoint (254^2) (504^2) (261^2) (518^2) 519 :=
  by decide +kernel

private theorem t4_261 : seq 4 (261^2-1) = 518^2 :=
  jump (k := 254) (r := 504) t4_254 c4_261

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_268 : Checkpoint (261^2) (518^2) (268^2) (532^2) 533 :=
  by decide +kernel

private theorem t4_268 : seq 4 (268^2-1) = 532^2 :=
  jump (k := 261) (r := 518) t4_261 c4_268

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_275 : Checkpoint (268^2) (532^2) (275^2) (546^2) 547 :=
  by decide +kernel

private theorem t4_275 : seq 4 (275^2-1) = 546^2 :=
  jump (k := 268) (r := 532) t4_268 c4_275

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_282 : Checkpoint (275^2) (546^2) (282^2) (560^2) 561 :=
  by decide +kernel

private theorem t4_282 : seq 4 (282^2-1) = 560^2 :=
  jump (k := 275) (r := 546) t4_275 c4_282

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_289 : Checkpoint (282^2) (560^2) (289^2) (574^2) 575 :=
  by decide +kernel

private theorem t4_289 : seq 4 (289^2-1) = 574^2 :=
  jump (k := 282) (r := 560) t4_282 c4_289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_295 : Checkpoint (289^2) (574^2) (295^2) (586^2) 587 :=
  by decide +kernel

private theorem t4_295 : seq 4 (295^2-1) = 586^2 :=
  jump (k := 289) (r := 574) t4_289 c4_295

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_301 : Checkpoint (295^2) (586^2) (301^2) (598^2) 599 :=
  by decide +kernel

private theorem t4_301 : seq 4 (301^2-1) = 598^2 :=
  jump (k := 295) (r := 586) t4_295 c4_301

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_307 : Checkpoint (301^2) (598^2) (307^2) (610^2) 611 :=
  by decide +kernel

private theorem t4_307 : seq 4 (307^2-1) = 610^2 :=
  jump (k := 301) (r := 598) t4_301 c4_307

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_313 : Checkpoint (307^2) (610^2) (313^2) (622^2) 623 :=
  by decide +kernel

private theorem t4_313 : seq 4 (313^2-1) = 622^2 :=
  jump (k := 307) (r := 610) t4_307 c4_313

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_319 : Checkpoint (313^2) (622^2) (319^2) (634^2) 635 :=
  by decide +kernel

private theorem t4_319 : seq 4 (319^2-1) = 634^2 :=
  jump (k := 313) (r := 622) t4_313 c4_319

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c4_320 : Checkpoint (319^2) (634^2) (320^2) (636^2) 637 :=
  by decide +kernel

private theorem t4_320 : seq 4 (320^2-1) = 636^2 :=
  jump (k := 319) (r := 634) t4_319 c4_320

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_106 : Checkpoint (86^2) (172^2) (106^2) (212^2) 213 :=
  by decide +kernel

private theorem t625_106 : seq 625 (106^2-1) = 212^2 :=
  jump (k := 86) (r := 172) seed_25_7396 c625_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_123 : Checkpoint (106^2) (212^2) (123^2) (246^2) 247 :=
  by decide +kernel

private theorem t625_123 : seq 625 (123^2-1) = 246^2 :=
  jump (k := 106) (r := 212) t625_106 c625_123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_138 : Checkpoint (123^2) (246^2) (138^2) (276^2) 277 :=
  by decide +kernel

private theorem t625_138 : seq 625 (138^2-1) = 276^2 :=
  jump (k := 123) (r := 246) t625_123 c625_138

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_151 : Checkpoint (138^2) (276^2) (151^2) (302^2) 303 :=
  by decide +kernel

private theorem t625_151 : seq 625 (151^2-1) = 302^2 :=
  jump (k := 138) (r := 276) t625_138 c625_151

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_163 : Checkpoint (151^2) (302^2) (163^2) (326^2) 327 :=
  by decide +kernel

private theorem t625_163 : seq 625 (163^2-1) = 326^2 :=
  jump (k := 151) (r := 302) t625_151 c625_163

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_174 : Checkpoint (163^2) (326^2) (174^2) (348^2) 349 :=
  by decide +kernel

private theorem t625_174 : seq 625 (174^2-1) = 348^2 :=
  jump (k := 163) (r := 326) t625_163 c625_174

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_185 : Checkpoint (174^2) (348^2) (185^2) (370^2) 371 :=
  by decide +kernel

private theorem t625_185 : seq 625 (185^2-1) = 370^2 :=
  jump (k := 174) (r := 348) t625_174 c625_185

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_195 : Checkpoint (185^2) (370^2) (195^2) (390^2) 391 :=
  by decide +kernel

private theorem t625_195 : seq 625 (195^2-1) = 390^2 :=
  jump (k := 185) (r := 370) t625_185 c625_195

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_205 : Checkpoint (195^2) (390^2) (205^2) (410^2) 411 :=
  by decide +kernel

private theorem t625_205 : seq 625 (205^2-1) = 410^2 :=
  jump (k := 195) (r := 390) t625_195 c625_205

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_214 : Checkpoint (205^2) (410^2) (214^2) (428^2) 429 :=
  by decide +kernel

private theorem t625_214 : seq 625 (214^2-1) = 428^2 :=
  jump (k := 205) (r := 410) t625_205 c625_214

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_223 : Checkpoint (214^2) (428^2) (223^2) (446^2) 447 :=
  by decide +kernel

private theorem t625_223 : seq 625 (223^2-1) = 446^2 :=
  jump (k := 214) (r := 428) t625_214 c625_223

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_231 : Checkpoint (223^2) (446^2) (231^2) (462^2) 463 :=
  by decide +kernel

private theorem t625_231 : seq 625 (231^2-1) = 462^2 :=
  jump (k := 223) (r := 446) t625_223 c625_231

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_239 : Checkpoint (231^2) (462^2) (239^2) (478^2) 479 :=
  by decide +kernel

private theorem t625_239 : seq 625 (239^2-1) = 478^2 :=
  jump (k := 231) (r := 462) t625_231 c625_239

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_247 : Checkpoint (239^2) (478^2) (247^2) (494^2) 495 :=
  by decide +kernel

private theorem t625_247 : seq 625 (247^2-1) = 494^2 :=
  jump (k := 239) (r := 478) t625_239 c625_247

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_254 : Checkpoint (247^2) (494^2) (254^2) (508^2) 509 :=
  by decide +kernel

private theorem t625_254 : seq 625 (254^2-1) = 508^2 :=
  jump (k := 247) (r := 494) t625_247 c625_254

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_261 : Checkpoint (254^2) (508^2) (261^2) (522^2) 523 :=
  by decide +kernel

private theorem t625_261 : seq 625 (261^2-1) = 522^2 :=
  jump (k := 254) (r := 508) t625_254 c625_261

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_268 : Checkpoint (261^2) (522^2) (268^2) (536^2) 537 :=
  by decide +kernel

private theorem t625_268 : seq 625 (268^2-1) = 536^2 :=
  jump (k := 261) (r := 522) t625_261 c625_268

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_275 : Checkpoint (268^2) (536^2) (275^2) (550^2) 551 :=
  by decide +kernel

private theorem t625_275 : seq 625 (275^2-1) = 550^2 :=
  jump (k := 268) (r := 536) t625_268 c625_275

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_282 : Checkpoint (275^2) (550^2) (282^2) (564^2) 565 :=
  by decide +kernel

private theorem t625_282 : seq 625 (282^2-1) = 564^2 :=
  jump (k := 275) (r := 550) t625_275 c625_282

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_289 : Checkpoint (282^2) (564^2) (289^2) (578^2) 579 :=
  by decide +kernel

private theorem t625_289 : seq 625 (289^2-1) = 578^2 :=
  jump (k := 282) (r := 564) t625_282 c625_289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_295 : Checkpoint (289^2) (578^2) (295^2) (590^2) 591 :=
  by decide +kernel

private theorem t625_295 : seq 625 (295^2-1) = 590^2 :=
  jump (k := 289) (r := 578) t625_289 c625_295

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_301 : Checkpoint (295^2) (590^2) (301^2) (602^2) 603 :=
  by decide +kernel

private theorem t625_301 : seq 625 (301^2-1) = 602^2 :=
  jump (k := 295) (r := 590) t625_295 c625_301

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_307 : Checkpoint (301^2) (602^2) (307^2) (614^2) 615 :=
  by decide +kernel

private theorem t625_307 : seq 625 (307^2-1) = 614^2 :=
  jump (k := 301) (r := 602) t625_301 c625_307

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_313 : Checkpoint (307^2) (614^2) (313^2) (626^2) 627 :=
  by decide +kernel

private theorem t625_313 : seq 625 (313^2-1) = 626^2 :=
  jump (k := 307) (r := 614) t625_307 c625_313

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_319 : Checkpoint (313^2) (626^2) (319^2) (638^2) 639 :=
  by decide +kernel

private theorem t625_319 : seq 625 (319^2-1) = 638^2 :=
  jump (k := 313) (r := 626) t625_313 c625_319

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem c625_320 : Checkpoint (319^2) (638^2) (320^2) (640^2) 641 :=
  by decide +kernel

private theorem t625_320 : seq 625 (320^2-1) = 640^2 :=
  jump (k := 319) (r := 638) t625_319 c625_320

theorem values_102400 : seq 4 102399 = 404496 ∧ seq 625 102399 = 409600 :=
  ⟨t4_320, t625_320⟩

theorem no_meeting_to_102400 (m n : ℕ) (hm : 25 ≤ m) (hn : n ≤ 102400) :
    seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  intro he
  have hh := seq_eq_of_eq_later he (j := 102399) (by omega)
  have hl : seq 625 102399 ≤ seq (m^2) 102399 :=
    seq_seed_mono _ (Nat.pow_le_pow_left hm 2)
  rw [hh, values_102400.1, values_102400.2] at hl
  omega


end OMA.S_oeis_a159629
