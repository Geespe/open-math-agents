import Lines

namespace OMA.S_oeis_a159629

/-- The three explicit tests used in Lines.cpp. Each such test permits
only two target offsets per source position and reads at most 12√k+1 letters. -/
def Three (k : ℕ) : Prop :=
  ∀ j : ℕ, j < 3 → Along k (2*k+1) (Nat.log 2 k)
    (1+(2*k-2*Nat.log 2 k-1)*j/8) (12*Nat.sqrt k)

theorem three_of_packed {k : ℕ} (hk : 0 < k) (hp : Packed k (2*k+1)) :
    Three k := by
  intro j hj
  have hq := Nat.log_lt_self 2 (by omega : k ≠ 0)
  apply along_of_packed hk hp (by omega)
  rw [show 2*(2*k+1)-2*k=2*k+2 by omega, Nat.mul_add (Nat.log 2 k), Nat.add_mul, Nat.one_mul]
  interval_cases j <;> omega

theorem three_unbounded (h : type_of% @OMA.S_oeis_a159629.main) (K : ℕ) :
    ∃ k ≥ K, Three k := by
  obtain ⟨k,hk,hp⟩ := packings_unbounded h 1 (by decide) (K+1)
  exact ⟨k,by omega,three_of_packed (by omega) hp⟩

/-- An upper bound on successful roots would refute the conjecture. -/
theorem three_obstruction (hb : ∃ K : ℕ, ∀ k ≥ K, ¬ Three k) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  rintro h
  obtain ⟨K,hK⟩ := hb
  obtain ⟨k,hk,ht⟩ := three_unbounded h K
  exact hK k hk ht

/-- The finite scan enters only as the explicit hypothesis bad.
This shows strict separation from the entire line, even between squares. -/
theorem three_finite {L : ℕ} (hl : 381 ≤ L)
    (bad : ∀ k ≥ 381, k < L → ¬ Three k)
    {m n : ℕ} (hm : 43 ≤ m) (hn : 0 < n) (hu : n ≤ L^2) :
    4*n < seq (m^2) (n-1) := by
  have sep : (2*L+1)^2 ≤ seq (43^2) (L^2-1) := by
    clear hu
    induction L, hl using Nat.le_induction with
    | base =>
      rw [root43_381]
      decide
    | succ k hk ih =>
      by_contra! h
      have hp := packed_forced (d:=1) (by decide : 0 < 43) (by omega : 0 < k)
        (ih (fun t ht ht' => bad t ht (by omega))) h
      exact bad k hk (by omega) (three_of_packed (by omega) hp)
  by_contra! he
  have h₁ : seq (43^2) (n-1) ≤ 4*(n-1+1) :=
    (seq_seed_mono _ (Nat.pow_le_pow_left hm 2)).trans
      (by rw [Nat.sub_add_cancel hn]; exact he)
  have h₂ := seq_linear_barrier h₁ (show n-1 ≤ L^2-1 by omega)
  have hL : 0 < L := by omega
  rw [Nat.sub_add_cancel (pow_pos hL 2)] at h₂
  have := sep.trans h₂
  nlinarith only [this, hL]

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.three_of_packed
#print axioms OMA.S_oeis_a159629.three_unbounded
#print axioms OMA.S_oeis_a159629.three_obstruction
#print axioms OMA.S_oeis_a159629.three_finite

