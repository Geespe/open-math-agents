import OMAStatements.S_oeis_a240697

/-!
# A240697 on the progression `n = 15t + 4`

In a Goldbach partition of `30t + 8` with `t ≥ 1`, each prime is 1, 7 or 19
modulo 30. Two distinct summands at distance at most six must therefore have
residues 1 and 7 and distance exactly six. This gives an equivalence between
the asserted minimum and a restricted sumset of consecutive-prime pairs.
-/

namespace A240697Progression

open OMA.S_oeis_a240697

/-- The indices of prime pairs starting at `30k + 1` and ending at `30k + 7`. -/
def B (k : ℕ) : Prop := (30 * k + 1).Prime ∧ (30 * k + 7).Prime

private theorem large_summand {p q t : ℕ} (ht : 1 ≤ t) (hp : p.Prime) (hq : q.Prime)
    (hs : p + q = 30 * t + 8) : 5 < p := by
  by_contra! h
  have := hp.two_le
  interval_cases p
  · have hq2 := (Nat.dvd_prime_two_le hq (show 2 ≤ 2 by decide)).mp (by omega)
    omega
  · have hq5 := (Nat.dvd_prime_two_le hq (show 2 ≤ 5 by decide)).mp (by omega)
    omega
  · norm_num at hp
  · have hq3 := (Nat.dvd_prime_two_le hq (show 2 ≤ 3 by decide)).mp (by omega)
    omega

private def rough (k : ℕ) : Prop := k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0

private theorem rough_residue {p : ℕ} (hp : p.Prime) (h : 5 < p) : rough (p % 30) := by
  unfold rough
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)]
  have h2 := (Nat.dvd_prime_two_le hp (show 2 ≤ 2 by decide)).mp
  have h3 := (Nat.dvd_prime_two_le hp (show 2 ≤ 3 by decide)).mp
  have h5 := (Nat.dvd_prime_two_le hp (show 2 ≤ 5 by decide)).mp
  exact ⟨fun e => by have := h2 (Nat.dvd_of_mod_eq_zero e); omega,
    fun e => by have := h3 (Nat.dvd_of_mod_eq_zero e); omega,
    fun e => by have := h5 (Nat.dvd_of_mod_eq_zero e); omega⟩

private theorem summand_residues {p q t : ℕ} (ht : 1 ≤ t) (hp : p.Prime) (hq : q.Prime)
    (hs : p + q = 30 * t + 8) : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 19 := by
  have finite_check : ∀ i j : Fin 30, (i.val + j.val) % 30 = 8 →
      rough i.val → rough j.val → i.val = 1 ∨ i.val = 7 ∨ i.val = 19 := by
    unfold rough
    decide
  exact finite_check ⟨p % 30, Nat.mod_lt _ (by decide)⟩ ⟨q % 30, Nat.mod_lt _ (by decide)⟩
    (by dsimp; omega) (rough_residue hp (large_summand ht hp hq hs))
    (rough_residue hq (large_summand ht hq hp (by omega)))

private theorem small_gap {t d : ℕ} (ht : 1 ≤ t) (hg : IsGap (15 * t + 4) d)
    (hd : d ≤ 6) : d = 6 ∧ ∃ i j : ℕ, i < j ∧ i + j = t ∧ B i ∧ B j := by
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpp', hmid, hqq', hout, hin, hdif⟩ := hg
  have r₁ := summand_residues ht hp hq' (by omega)
  have r₂ := summand_residues ht hp' hq (by omega)
  have r₃ := summand_residues ht hq hp' (by omega)
  have r₄ := summand_residues ht hq' hp (by omega)
  have close_residues {x y : ℕ} (hxy : x < y) (hclose : y ≤ x + 6)
      (rx : x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 19)
      (ry : y % 30 = 1 ∨ y % 30 = 7 ∨ y % 30 = 19) :
      x % 30 = 1 ∧ y = x + 6 := by
    rcases rx with e | e | e <;> rcases ry with f | f | f <;> omega
  obtain ⟨ep, ep'⟩ := close_residues hpp' (by omega) r₁ r₂
  obtain ⟨eq, eq'⟩ := close_residues hqq' (by omega) r₃ r₄
  refine ⟨by omega, p / 30, q / 30, by omega, by omega, ?_, ?_⟩
  · exact ⟨by convert hp using 1; omega, by convert hp' using 1; omega⟩
  · exact ⟨by convert hq using 1; omega, by convert hq' using 1; omega⟩

private theorem attained {n : ℕ} (h : a n ≠ 0) : IsGap n (a n) := by
  have hne : {d : ℕ | IsGap n d}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    exact h (by rw [a, hcon, Nat.sInf_empty])
  exact Nat.sInf_mem (s := {d : ℕ | IsGap n d}) hne

/-- Exact characterization of the minimum being six on this progression. -/
theorem six_iff_restricted_sum {t : ℕ} (ht : 1 ≤ t) :
    a (15 * t + 4) = 6 ↔ ∃ i j : ℕ, i < j ∧ i + j = t ∧ B i ∧ B j := by
  constructor
  · intro h
    exact (small_gap ht (attained (by omega : a (15 * t + 4) ≠ 0)) (by omega)).2
  · rintro ⟨i, j, hij, hsum, ⟨hi, hi'⟩, ⟨hj, hj'⟩⟩
    have hg : IsGap (15 * t + 4) 6 :=
      ⟨_, _, _, _, hi, hi', hj, hj', by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hne : {d : ℕ | IsGap (15 * t + 4) d}.Nonempty := ⟨6, hg⟩
    have ha : IsGap (15 * t + 4) (a (15 * t + 4)) := Nat.sInf_mem hne
    have hle : a (15 * t + 4) ≤ 6 := Nat.sInf_le (s := {d : ℕ | IsGap (15 * t + 4) d}) hg
    exact (small_gap ht ha hle).1

/-- The conjecture would make `B` a restricted additive basis from 94 onward. -/
theorem basis_from_94 (hmain : type_of% @OMA.S_oeis_a240697.main) {t : ℕ} (ht : 94 ≤ t) :
    ∃ i j : ℕ, i < j ∧ i + j = t ∧ B i ∧ B j := by
  have hn : 15 * t + 4 ∉ listed := by
    intro hm
    simp [listed] at hm
    omega
  have h := hmain (15 * t + 4) (by omega) hn
  have h₀ : a (15 * t + 4) ≠ 0 := by rcases h with h | h | h <;> omega
  have h₆ : a (15 * t + 4) ≤ 6 := by rcases h with h | h | h <;> omega
  exact (small_gap (by omega) (attained h₀) h₆).2

/-- The claimed cutoff is sharp. The preceding integer 93 has no representation. -/
theorem no_sum_at_93 : ¬ ∃ i j : ℕ, i < j ∧ i + j = 93 ∧ B i ∧ B j := by
  have check : ∀ i : Fin 47, ¬(B i.val ∧ B (93 - i.val)) := by
    intro i
    fin_cases i <;> norm_num [B]
  rintro ⟨i, j, hij, hs, hi, hj⟩
  exact check ⟨i, by omega⟩ ⟨hi, by simpa only [show 93 - i = j by omega] using hj⟩

/-- All the primes in the pairs defining `B` are consecutive. -/
theorem no_prime_between {k : ℕ} (hk : B k) {r : ℕ}
    (h₁ : 30 * k + 1 < r) (h₂ : r < 30 * k + 7) : ¬r.Prime := by
  intro hr
  obtain ⟨hp, _⟩ := hk
  have hpos := hp.two_le
  have h2 := (Nat.dvd_prime_two_le hr (show 2 ≤ 2 by decide)).mp
  have h3 := (Nat.dvd_prime_two_le hr (show 2 ≤ 3 by decide)).mp
  have h5 := (Nat.dvd_prime_two_le hr (show 2 ≤ 5 by decide)).mp
  have hdiv : 2 ∣ r ∨ 3 ∣ r ∨ 5 ∣ r := by
    have offsets : r = 30 * k + 2 ∨ r = 30 * k + 3 ∨ r = 30 * k + 4 ∨
        r = 30 * k + 5 ∨ r = 30 * k + 6 := by omega
    rcases offsets with e | e | e | e | e
    · exact .inl ⟨15 * k + 1, by omega⟩
    · exact .inr (.inl ⟨10 * k + 1, by omega⟩)
    · exact .inl ⟨15 * k + 2, by omega⟩
    · exact .inr (.inr ⟨6 * k + 1, by omega⟩)
    · exact .inl ⟨15 * k + 3, by omega⟩
  rcases hdiv with h | h | h
  · have := h2 h; omega
  · have := h3 h; omega
  · have := h5 h; omega

/-- The conjecture entails arbitrarily large consecutive prime pairs of this form. -/
theorem unbounded_pairs (hmain : type_of% @OMA.S_oeis_a240697.main) (bound : ℕ) :
    ∃ k, bound < k ∧ B k := by
  obtain ⟨i, j, hij, hsum, _, hj⟩ := basis_from_94 hmain (t := 2 * bound + 94) (by omega)
  exact ⟨j, by omega, hj⟩

#print axioms six_iff_restricted_sum
#print axioms basis_from_94
#print axioms no_sum_at_93
#print axioms no_prime_between
#print axioms unbounded_pairs

end A240697Progression
