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

/- The rest of this file proves a conditional result. None of the three
   tests on finite words below is assumed to be known for sums of squares. -/

/-- Below or on the line r = 2k, one output block is insufficient. -/
def LowerTest : Prop :=
  ∃ K, ∀ k ≥ K, ∀ r, k < r → r ≤ 2*k → ¬ Reach k r (r+1)

/-- Two output blocks suffice in a band of roots above the line.
    The width need only extend a fixed additive distance past 4k. -/
def UpperTest : Prop :=
  ∀ D, ∃ K, ∀ k ≥ K, ∀ r, 2*k ≤ r → r ≤ 4*k+D → Reach k r (r+2)

/-- Arbitrarily far above the line there are fixed offsets at which
    one output block is eventually insufficient. -/
def FarTest : Prop :=
  ∀ B, ∃ d ≥ B, ∃ K, ∀ k ≥ K, ¬ Reach k (2*k+d) (2*k+d+1)

theorem reach_scale {k a b : ℕ} (h : Reach k a b) (j : ℕ) :
    Reach k (2^j*a) (2^j*b) := by
  obtain ⟨f, ha, hb, hf⟩ := h
  have hsq (x : ℕ) : (2^j*x)^2 = 4^j*x^2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    rfl
  refine ⟨fun t => 4^j * f t, ?_, ?_, ?_⟩
  · rw [hsq]
    exact Nat.mul_le_mul_left _ ha
  · rw [hsq]
    exact Nat.mul_le_mul_left _ hb
  · intro i hi hj
    obtain ⟨hlt, hc⟩ := hf i hi hj
    exact ⟨Nat.mul_lt_mul_of_pos_left hlt (by positivity),
      (c_four_pow_mul _ _).trans hc⟩

private theorem root_lower (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    m+k-1 ≤ rootAt m k := by
  apply unsquare
  rw [root_sq hm hk]
  exact seq_seed_square_lower m k hm hk

private theorem scaled_bound (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    rootAt m k ≤ 2^m * k := by
  induction k, (show 1 ≤ k by omega) using Nat.le_induction with
  | base =>
    have hx : m < 2^m := Nat.lt_pow_self (by decide)
    simpa [rootAt, seq, pow_two] using hx.le
  | succ k hpos ih =>
    apply (reach_from_walk hm (by omega : 0 < k)).mp
    have h : Reach k k (k+1) := by
      have h₀ : 0 < k^2 := by positivity
      have h₁ : 0 < (k+1)^2 := by positivity
      refine ⟨fun i => i+1, by dsimp; omega, by dsimp; omega, ?_⟩
      intro i _ _
      exact ⟨by dsimp; omega, rfl⟩
    exact reach_weaken (ih (by omega)) le_rfl (reach_scale h m)

/-- A bound at one dyadic scale gives a bound at half that scale.
    The new constant may depend on the previous scale and its threshold. -/
private theorem lower_scale (hu : UpperTest) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (∃ D K, ∀ k ≥ K, rootAt m k ≤ 2^j*(2*k+D)) →
      ∃ D K, ∀ k ≥ K, rootAt m k ≤ 2*k+D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rintro ⟨D, K, h⟩
    obtain ⟨L, hL⟩ := hu (2*D)
    let T := K+L+1
    let E := 2*T+2*D
    apply ih
    refine ⟨E, T, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      calc
        rootAt m T ≤ 2^(j+1)*(2*T+D) := h T (by dsimp [T]; omega)
        _ = 2^j*(2*T+E) := by dsimp [E]; rw [pow_succ]; ring
    | succ k hk hprev =>
      have hpos : 0 < k := by dsimp [T] at hk; omega
      have hLt : L ≤ k := by dsimp [T] at hk; omega
      have ht := hL k hLt (2*k+E) (by omega) (by dsimp [E]; omega)
      have hx := (reach_from_walk hm hpos).mp
        (reach_weaken hprev le_rfl (reach_scale ht j))
      rw [show 2*(k+1)+E = 2*k+E+2 by omega]
      exact hx

theorem eventual_upper (hu : UpperTest) {m : ℕ} (hm : 0 < m) :
    ∃ D K, ∀ k ≥ K, rootAt m k ≤ 2*k+D := by
  apply lower_scale hu hm m
  exact ⟨0, 1, fun k hk => (scaled_bound m hm k hk).trans
    (Nat.mul_le_mul_left _ (by omega))⟩

/-- With the two band estimates, both sides approach the line without
    crossing it. The integral distance eventually achieves its minimum. -/
theorem stabilized (hl : LowerTest) (hu : UpperTest) {m : ℕ} (hm : 2 ≤ m) :
    ∃ d : ℤ, ∃ K, ∀ k ≥ K, (rootAt m k : ℤ) = 2*(k:ℤ)+d := by
  obtain ⟨D, K, hK⟩ := eventual_upper hu (by omega : 0 < m)
  obtain ⟨A, hA⟩ := hl
  obtain ⟨B, hB⟩ := hu D
  let T := K+A+B+1
  let e (k : ℕ) := (rootAt m k - 2*k) + (2*k - rootAt m k)
  have drift (k : ℕ) (hk : T ≤ k) :
      rootAt m (k+1) = rootAt m k+2 ∨ e (k+1) < e k := by
    dsimp [T] at hk
    have hpos : 0 < k := by omega
    have hlo (r : ℕ) (h₁ : k < r) (h₂ : r ≤ 2*k) : r+2 ≤ stepRoot k r := by
      have ht := hA k (by omega) r h₁ h₂
      rw [reach_iff hpos] at ht
      omega
    have hup (r : ℕ) (h₁ : 2*k ≤ r) (h₂ : r ≤ 4*k+D) : stepRoot k r ≤ r+2 :=
      (reach_iff hpos).mp (hB k (by omega) r h₁ h₂)
    have hc := hlo (2*k) (by omega) le_rfl
    have hc' := hup (2*k) le_rfl (by omega)
    have hw := step_walk (by omega : 0 < m) hpos
    have hx := root_lower m k (by omega) hpos
    have hy := hK k (by omega)
    dsimp [e]
    rcases le_total (rootAt m k) (2*k) with hr|hr
    · have h₁ := hlo (rootAt m k) (by omega) hr
      have h₂ := step_mono hpos hr
      omega
    · have h₁ := hup (rootAt m k) hr (by omega)
      have h₂ := step_mono hpos hr
      omega
  let V : Set ℕ := {v | ∃ k ≥ T, e k = v}
  obtain ⟨L, hLT, hmin⟩ := @Nat.sInf_mem V ⟨e T, T, le_rfl, rfl⟩
  refine ⟨(rootAt m L : ℤ)-2*(L:ℤ), L, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rcases drift k (by omega) with he|he
    · omega
    · have lower : sInf V ≤ e (k+1) := Nat.sInf_le ⟨k+1, by omega, rfl⟩
      have same : e k = e L := by dsimp [e]; omega
      omega

theorem far_seeds (hf : FarTest) (B : ℕ) :
    ∃ M ≥ 2, ∃ K, ∀ m ≥ M, ∀ k ≥ K, 2*k+B ≤ rootAt m k := by
  obtain ⟨d, hd, L, hL⟩ := hf B
  refine ⟨L+d+2, by omega, L+1, ?_⟩
  intro m hm
  have line : ∀ k ≥ L+1, 2*k+d ≤ rootAt m k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hx := root_lower m (L+1) (by omega) (by omega)
      omega
    | succ k hk ih =>
      have hpos : 0 < k := by omega
      have hx := hL k (by omega)
      rw [reach_iff hpos] at hx
      have hs := step_mono hpos ih
      rw [step_walk (by omega : 0 < m) hpos] at hs
      omega
  intro k hk
  exact (Nat.add_le_add_left hd (2*k)).trans (line k hk)

private theorem root_mono {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) :
    rootAt a k ≤ rootAt b k := by
  apply unsquare
  rw [root_sq ha hk, root_sq (by omega : 0 < b) hk]
  exact seq_seed_mono _ (Nat.pow_le_pow_left hab 2)

/-- Each seed from 2 onwards has an integer offset. The offsets are
    ordered by seed, unbounded, and classify eventual agreement exactly. -/
theorem class_offsets (hl : LowerTest) (hu : UpperTest) (hf : FarTest) :
    ∃ d : ℕ → ℤ, Monotone d ∧
      (∀ m ≥ 2, ∃ K, ∀ k ≥ K, (rootAt m k : ℤ) = 2*(k:ℤ)+d m) ∧
      (∀ B : ℕ, ∃ m ≥ 2, (B:ℤ) ≤ d m) ∧
      (∀ m ≥ 2, ∀ j ≥ 2, d m = d j ↔
        ∃ N : ℕ, ∀ n > N, seq (m^2) (n-1) = seq (j^2) (n-1)) := by
  classical
  have h (m : ℕ) := stabilized hl hu (show 2 ≤ max m 2 from le_max_right _ _)
  choose d K hd using h
  have ht (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : K m ≤ k) :
      (rootAt m k : ℤ) = 2*(k:ℤ)+d m := by
    simpa only [max_eq_left hm] using hd m k hk
  refine ⟨d, ?_, fun m hm => ⟨K m, ht m hm⟩, ?_, ?_⟩
  · intro a b hab
    let k := K a + K b + 1
    have ha := hd a k (by dsimp [k]; omega)
    have hb := hd b k (by dsimp [k]; omega)
    have hx := root_mono (by omega : 0 < max a 2)
      (max_le_max_right 2 hab) (by dsimp [k]; omega : 0 < k)
    omega
  · intro B
    obtain ⟨m, hm, L, hL⟩ := far_seeds hf B
    refine ⟨m, hm, ?_⟩
    have hx := hL m le_rfl (L+K m) (by omega)
    have he := ht m hm (L+K m) (by omega)
    omega
  · intro m hm j hj
    constructor
    · intro he
      let k := K m + K j + 1
      have hk : 0 < k := by dsimp [k]; omega
      have hx := ht m hm k (by dsimp [k]; omega)
      have hy := ht j hj k (by dsimp [k]; omega)
      have hz : rootAt m k = rootAt j k := by omega
      apply (seq_eventually_eq_iff_square_hit _ _).mpr
      exact ⟨k, hk, (root_sq (by omega : 0 < m) hk).symm.trans
        ((congrArg (fun x : ℕ => x^2) hz).trans (root_sq (by omega : 0 < j) hk))⟩
    · rintro ⟨N, hN⟩
      let k := N + K m + K j + 1
      have hx := ht m hm k (by dsimp [k]; omega)
      have hy := ht j hj k (by dsimp [k]; omega)
      have hs : k ≤ k^2 := Nat.le_self_pow (by decide) k
      have hh : N < k := by dsimp [k]; omega
      have hz : rootAt m k = rootAt j k := congrArg Nat.sqrt (hN (k^2) (by omega))
      omega

/-- The upper and far tests alone guarantee arbitrarily many distinct
    classes. Each seed is permanently separated from all sufficiently
    large seeds. No test below the line is needed for this conclusion. -/
theorem finite_classes (hu : UpperTest) (hf : FarTest) (m : ℕ) (hm : 0 < m) :
    ∃ M, ∀ j ≥ M, ∀ n : ℕ, seq (m^2) n < seq (j^2) n := by
  obtain ⟨D, K, hK⟩ := eventual_upper hu hm
  obtain ⟨L, _, T, hT⟩ := far_seeds hf (D+1)
  refine ⟨m+L, ?_⟩
  intro j hj n
  have hle : seq (m^2) n ≤ seq (j^2) n :=
    seq_seed_mono n (Nat.pow_le_pow_left (by omega) 2)
  by_contra! hn
  let k := n+K+T+1
  have hh : n < k := by dsimp [k]; omega
  have hs : k ≤ k^2 := Nat.le_self_pow (by decide) k
  have he := seq_eq_of_eq_later (hle.antisymm hn) (show n ≤ k^2-1 by omega)
  have hz : rootAt m k = rootAt j k := congrArg Nat.sqrt he
  have hx := hK k (by dsimp [k]; omega)
  have hy := hT j (by omega) k (by dsimp [k]; omega)
  omega

theorem conditional_refutation (hf : FarTest) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro h
  obtain ⟨M, _, K, hK⟩ := far_seeds hf 1
  let m := M+3
  obtain ⟨N, hN⟩ := h m (by dsimp [m]; omega)
  let k := N+K+1
  have hh : N < k := by dsimp [k]; omega
  have hs : k ≤ k^2 := Nat.le_self_pow (by decide) k
  have ht := hK m (by dsimp [m]; omega) k (by dsimp [k]; omega)
  have hbase : rootAt m k ≤ 2*k := by
    apply unsquare
    rw [root_sq (by dsimp [m]; omega) (by omega), hN (k^2) (by omega)]
    have hx := seq_base_upper (k^2-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2)] at hx
    simpa [mul_pow] using hx
  omega

end OMA.S_oeis_a159629

