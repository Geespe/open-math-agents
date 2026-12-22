import OMAStatements.S_oeis_a240697

namespace A240697Gap23

open OMA.S_oeis_a240697

private theorem prime_residue {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 < k) :
    p = k ∨ p % k ≠ 0 := by
  by_contra! hc
  have h := hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hc.2)
  omega

private theorem consecutive {p : ℕ} (hr : p % 30 = 23) :
    ∀ k, p < k → k < p + 6 → ¬ Nat.Prime k := by
  intro k h1 h2 hk
  have hpos : k = p + 1 ∨ k = p + 2 ∨ k = p + 3 ∨ k = p + 4 ∨ k = p + 5 := by omega
  rcases hpos with h | h | h | h | h
  · have := prime_residue hk 2 (by decide); omega
  · have := prime_residue hk 5 (by decide); omega
  · have := prime_residue hk 2 (by decide); omega
  · have := prime_residue hk 3 (by decide); omega
  · have := prime_residue hk 2 (by decide); omega

private theorem allowed_five {p : ℕ} (h₁ : p % 5 ≠ 0) (h₂ : (p + 6) % 5 ≠ 0) :
    p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by omega

private theorem both_three {p q : ℕ} (hp : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3)
    (hq : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3) (hs : (p + q + 6) % 5 = 2) :
    p % 5 = 3 ∧ q % 5 = 3 := by
  rcases hp with h | h | h <;> rcases hq with g | g | g <;> omega

set_option maxHeartbeats 2000000 in
/-- For n = 41 (mod 105), every allowed minimum gives two consecutive-prime
gaps of six, each starting at a prime equal to 23 modulo 30. -/
theorem force_pairs {n : ℕ} (hn : n % 105 = 41)
    (ha : a n = 2 ∨ a n = 4 ∨ a n = 6) :
    a n = 6 ∧ ∃ p q : ℕ, p + 6 ≤ q ∧ p + q + 6 = 2 * n ∧
      p % 30 = 23 ∧ q % 30 = 23 ∧
      p.Prime ∧ (p + 6).Prime ∧ q.Prime ∧ (q + 6).Prime ∧
      (∀ k, p < k → k < p + 6 → ¬ Nat.Prime k) ∧
      (∀ k, q < k → k < q + 6 → ¬ Nat.Prime k) := by
  have hn3 : n % 3 = 2 := by omega
  have hn5 : n % 5 = 1 := by omega
  have hn7 : n % 7 = 6 := by omega
  have hne : {d : ℕ | IsGap n d}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hz : a n = 0 := by rw [a, hempty, Nat.sInf_empty]
    omega
  have hg : IsGap n (a n) := Nat.sInf_mem (s := {d : ℕ | IsGap n d}) hne
  obtain ⟨p, b, q, e, hp, hb, hq, he, hpb, hbq, hqe, hpe, hbqs, hd⟩ := hg
  have hp3 := prime_residue hp 3 (by decide)
  have hb3 := prime_residue hb 3 (by decide)
  have hq3 := prime_residue hq 3 (by decide)
  have he3 := prime_residue he 3 (by decide)
  have hq7 := prime_residue hq 7 (by decide)
  have he7 := prime_residue he 7 (by decide)
  have h6 : a n = 6 := by omega
  have hp5 := prime_residue hp 5 (by decide)
  have hb5 := prime_residue hb 5 (by decide)
  have hq5 := prime_residue hq 5 (by decide)
  have he5 := prime_residue he 5 (by decide)
  have hp2 := prime_residue hp 2 (by decide)
  have hq2 := prime_residue hq 2 (by decide)
  have hpr3 : p % 3 = 2 ∧ q % 3 = 2 := by omega
  have hbg : b = p + 6 := by omega
  have heg : e = q + 6 := by omega
  subst b e
  have hpm := allowed_five (hp5.resolve_left (by omega)) (hb5.resolve_left (by omega))
  have hqm := allowed_five (hq5.resolve_left (by omega)) (he5.resolve_left (by omega))
  have hpr5 := both_three hpm hqm (by omega)
  have hpr : p % 30 = 23 ∧ q % 30 = 23 := by omega
  exact ⟨h6, p, q, hbq, by omega, hpr.1, hpr.2, hp, hb, hq, he,
    consecutive hpr.1, consecutive hpr.2⟩

/-- The conjecture forces every integer seven times t plus one to be a sum of
two distinct indices of the prime pairs 30i+23, 30i+29. -/
theorem restricted_sums (hmain : type_of% @OMA.S_oeis_a240697.main) (t : ℕ) :
    a (105 * t + 41) = 6 ∧ ∃ i j : ℕ, i < j ∧ i + j = 7 * t + 1 ∧
      (30 * i + 23).Prime ∧ (30 * i + 29).Prime ∧
      (30 * j + 23).Prime ∧ (30 * j + 29).Prime := by
  have hl : 105 * t + 41 ∉ listed := by
    intro h
    simp [listed] at h
    omega
  have hn : (105 * t + 41) % 105 = 41 := by omega
  obtain ⟨ha, p, q, horder, hsum, hp23, hq23, hp, hb, hq, he, _, _⟩ :=
    force_pairs hn (hmain _ (by omega) hl)
  refine ⟨ha, p / 30, q / 30, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · convert hp using 1
    omega
  · convert hb using 1
    omega
  · convert hq using 1
    omega
  · convert he using 1
    omega

/-- The conjecture would therefore give arbitrarily large consecutive primes
at distance six whose lower endpoint is 23 modulo 30. -/
theorem unbounded_pairs (hmain : type_of% @OMA.S_oeis_a240697.main) (B : ℕ) :
    ∃ q, B < q ∧ q % 30 = 23 ∧ q.Prime ∧ (q + 6).Prime ∧
      ∀ k, q < k → k < q + 6 → ¬ Nat.Prime k := by
  let n := 105 * (B + 5805) + 41
  have hbig : 5804 < n ∧ B < n := by dsimp [n]; omega
  have hlisted : n ∉ listed := by
    intro h
    simp only [listed, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hn : n % 105 = 41 := by dsimp [n]; omega
  obtain ⟨_, p, q, horder, hsum, _, h23, _, _, hq, he, _, hc⟩ :=
    force_pairs hn (hmain n (by omega) hlisted)
  exact ⟨q, by omega, h23, hq, he, hc⟩

#print axioms restricted_sums
#print axioms unbounded_pairs

end A240697Gap23
