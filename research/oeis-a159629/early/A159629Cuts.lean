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

theorem common_endpoint {k r R : ℕ} (hk : 0 < k) (hR : 0 < R) :
    (stepRoot k r = R ∧ stepRoot k (r+1) = R) ↔
    (Reach k (r+1) R ∧ ¬ Reach k r (R-1)) := by
  rw [reach_iff hk, reach_iff hk]
  have hh := step_mono hk (show r ≤ r+1 by omega)
  omega

/-- The smallest walk d roots ahead of the base can lose distance
    relative to the base over block k. The base need not advance by two. -/
def Defect (k d : ℕ) : Prop :=
  Reach k (rootAt 2 k + d) (rootAt 2 (k+1) + d - 1)

theorem defect_one {k : ℕ} (hk : 0 < k) :
    Defect k 1 ↔ stepRoot k (rootAt 2 k + 1) = rootAt 2 (k+1) := by
  rw [Defect, reach_iff hk]
  have hh := step_mono hk (show rootAt 2 k ≤ rootAt 2 k + 1 by omega)
  rw [step_walk (by decide : 0 < 2) hk] at hh
  omega

/-- Even if the gap grows and shrinks repeatedly, its first descent
    below each level witnesses a defect. Larger levels are crossed first. -/
theorem ordered_defects {K L m h : ℕ} (hK : 0 < K) (hKL : K ≤ L) (hm : 0 < m)
    (hinit : rootAt 2 K + h ≤ rootAt m K)
    (hmeet : rootAt m L = rootAt 2 L) :
    ∃ v : ℕ → ℕ, Antitone v ∧ ∀ d, 0 < d → d ≤ h →
      K ≤ v d ∧ v d < L ∧ Defect (v d) d := by
  let E (d : ℕ) : Set ℕ := {i | K ≤ i ∧ rootAt m i < rootAt 2 i + max d 1}
  let t (d : ℕ) := sInf (E d)
  have hL (d : ℕ) : L ∈ E d := by
    refine ⟨hKL, ?_⟩
    rw [hmeet]
    omega
  have hit (d : ℕ) : t d ∈ E d := Nat.sInf_mem ⟨L, hL d⟩
  have first (d i : ℕ) (hi : i ∈ E d) : t d ≤ i := Nat.sInf_le hi
  let v (d : ℕ) := t d - 1
  refine ⟨v, ?_, ?_⟩
  · intro a b hab
    have ha := hit a
    have hb : t a ∈ E b := ⟨ha.1, ha.2.trans_le (Nat.add_le_add_left
      (max_le_max_right 1 hab) _)⟩
    exact Nat.sub_le_sub_right (first b _ hb) 1
  · intro d hd hdh
    obtain ⟨hl, hu⟩ := hit d
    have htop := first d L (hL d)
    have hstrict : K < t d := by
      by_contra! hsmall
      have hEq : t d = K := by omega
      rw [hEq] at hu
      omega
    have hsucc : v d + 1 = t d := by unfold v; omega
    have hv : K ≤ v d := by omega
    have hstart : rootAt 2 (v d) + d ≤ rootAt m (v d) := by
      by_contra! he
      have := first d (v d) ⟨hv, by omega⟩
      omega
    refine ⟨hv, by omega, ?_⟩
    have hend : rootAt m (v d + 1) ≤ rootAt 2 (v d + 1) + d - 1 := by
      rw [hsucc]
      omega
    exact reach_weaken hstart hend (reach_walk hm (by omega))

theorem coalescence_forces_defects (h : type_of% @OMA.S_oeis_a159629.main)
    (K d : ℕ) (hd : 0 < d) : ∃ k ≥ K, Defect k d := by
  let m := rootAt 2 (K+1) + d + 3
  obtain ⟨N, hN⟩ := h m (by dsimp [m]; omega)
  let L := N+K+1
  have hinit : rootAt 2 (K+1) + d ≤ rootAt m (K+1) := by
    apply unsquare
    rw [root_sq (m := m) (k := K+1) (by dsimp [m]; omega) (by omega)]
    exact (Nat.pow_le_pow_left (show rootAt 2 (K+1) + d ≤ m+(K+1)-1 by
      dsimp [m]; omega) 2).trans (seq_seed_square_lower m _ (by dsimp [m]; omega) (by omega))
  have hmeet : rootAt m L = rootAt 2 L := by
    apply congrArg Nat.sqrt
    exact hN (L^2) (lt_of_lt_of_le (show N < L by dsimp [L]; omega)
      (Nat.le_self_pow (by decide) L))
  obtain ⟨v, _, hv⟩ := ordered_defects (by omega) (by dsimp [L]; omega)
    (by dsimp [m]; omega) hinit hmeet
  obtain ⟨hk, _, hdef⟩ := hv d hd le_rfl
  exact ⟨v d, by omega, hdef⟩

/-- A clipped lower bound on the number of roots between two walks.
    The distance can increase on a recovery block. -/
theorem survives {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (p : ℕ → ℕ)
    (hinit : rootAt 2 K + p K ≤ rootAt m K)
    (hpos : ∀ k ≥ K, 0 < p k)
    (hstep : ∀ k ≥ K, ¬ Reach k (rootAt 2 k + p k)
      (rootAt 2 (k+1) + p (k+1) - 1)) :
    ∀ n, seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  have hsep : ∀ k ≥ K, rootAt 2 k + p k ≤ rootAt m k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hinit
    | succ k hk ih =>
      by_contra! he
      exact hstep k hk (reach_weaken ih (by omega) (reach_walk hm (by omega : 0 < k)))
  intro n he
  let L := n + K
  have hk : K ≤ L := Nat.le_add_left _ _
  have hle : n ≤ L^2 := le_trans (Nat.le_add_right _ _) (Nat.le_self_pow (by decide) L)
  have hh : rootAt m L = rootAt 2 L :=
    congrArg Nat.sqrt (seq_eq_of_eq_later he (j := L^2-1) (by omega))
  have := hsep L hk
  have := hpos L hk
  omega

end OMA.S_oeis_a159629
