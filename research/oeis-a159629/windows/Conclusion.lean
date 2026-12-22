import Windows
import Certificates
namespace OMA.S_oeis_a159629

/-- A k+1 letter interval that costs at most k+d skips.
    Every match uses at most 2*k+d+1 consecutive target positions. -/
def CheapArc (k d i : ℕ) : Prop :=
  ∃ v : ℕ → ℕ, MonotoneOn v (Set.Iic k) ∧ v 0 ≤ 2*k+2*d ∧
    v k ≤ v 0+k+d ∧
    ∀ j ≤ k, letter k (i+j) = letter (2*k+d) (i+j+v j)

theorem opposite_arcs {k d : ℕ} (p : Packed k (2*k+d))
    {i : ℕ} (hi : i < k) : CheapArc k d i ∨ CheapArc k d (i+k) := by
  have low (a : ℕ) (h : ¬ CheapArc k d a) : CostBound k (2*k+d) a k (k+d+1) := by
    intro v hv hb he
    by_contra! hs
    exact h ⟨v,hv,by omega,by omega,he⟩
  by_contra! h
  have H := opposite_bound (by omega) p hi (low _ h.1) (low _ h.2)
  omega

/-- Rounding the initial displacement down to a grid point costs at most
    s-1 extra target letters. The final interval ends at the true cap. -/
def GridArc (k d i s q : ℕ) : Prop :=
  q*s ≤ 2*k+2*d ∧ ∃ v : ℕ → ℕ,
    MonotoneOn v (Set.Iic k) ∧ q*s ≤ v 0 ∧
    v k ≤ min (q*s+s-1) (2*k+2*d) + k+d ∧
    ∀ j ≤ k, letter k (i+j) = letter (2*k+d) (i+j+v j)

theorem grid_of_cheap {k d i s : ℕ} (hs : 0 < s) (h : CheapArc k d i) :
    ∃ q ≤ (2*k+2*d)/s, GridArc k d i s q := by
  obtain ⟨v,hv,hb,hl,he⟩ := h
  have lo : v 0/s*s ≤ v 0 := Nat.div_mul_le_self _ _
  have up := Nat.mod_lt (v 0) hs
  have eq := Nat.div_add_mod (v 0) s
  rw [Nat.mul_comm s] at eq
  refine ⟨v 0/s,Nat.div_le_div_right hb,lo.trans hb,v,hv,lo,?_,he⟩
  omega

/-- The original conjecture requires arbitrarily large roots where, for
    every phase, at least one half fits on every grid of the given size. -/
theorem grid_necessary (H : type_of% @OMA.S_oeis_a159629.main)
    (d : ℕ) (hd : 0 < d) (K : ℕ) :
    ∃ k ≥ K, ∀ i < k, ∀ s : ℕ, 0 < s →
      ∃ q ≤ (2*k+2*d)/s, GridArc k d i s q ∨ GridArc k d (i+k) s q := by
  obtain ⟨k,hk,p⟩ := packings_unbounded H d hd K
  refine ⟨k,hk,?_⟩
  intro i hi s hs
  rcases opposite_arcs p hi with h|h
  · obtain ⟨q,hq,hq'⟩ := grid_of_cheap hs h
    exact ⟨q,hq,Or.inl hq'⟩
  · obtain ⟨q,hq,hq'⟩ := grid_of_cheap hs h
    exact ⟨q,hq,Or.inr hq'⟩

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.hits_bound
#print axioms OMA.S_oeis_a159629.cost_sum_bound
#print axioms OMA.S_oeis_a159629.opposite_arcs
#print axioms OMA.S_oeis_a159629.grid_necessary


namespace OMA.S_oeis_a159629

theorem survives_43 {m n : ℕ} (hm : 43 ≤ m) (hn : 0 < n) (hu : n ≤ 381^2) :
    4*n < seq (m^2) (n-1) := by
  by_contra! h
  have h₁ : seq (43^2) (n-1) ≤ 4*(n-1+1) :=
    (seq_seed_mono (n-1) (Nat.pow_le_pow_left hm 2)).trans (by rw [Nat.sub_add_cancel hn]; exact h)
  have h₂ := seq_linear_barrier h₁ (show n-1 ≤ 381^2-1 by omega)
  rw [root43_381] at h₂
  norm_num at h₂

/-- Any actual meeting for a seed of at least 43 must pass *all* the
opposite-arc tests at a common root beyond the certified prefix. -/
theorem necessary_43 {m n : ℕ} (hm : 43 ≤ m) (hn : 0 < n)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ k ≥ 381, k^2 < n ∧ ∀ i < k, CheapArc k 1 i ∨ CheapArc k 1 (i+k) := by
  have hb : (2*381+1)^2 ≤ seq (m^2) (381^2-1) := by
    have hl : seq (43^2) (381^2-1) ≤ seq (m^2) (381^2-1) :=
      seq_seed_mono _ (Nat.pow_le_pow_left hm 2)
    rw [root43_381] at hl
    exact le_trans (by decide : (2*381+1)^2 ≤ 764^2) hl
  obtain ⟨k,hk,ht,p⟩ := packing_after (by omega : 0 < m) (by decide : 0 < 381)
    (by decide : 0 < 1) hb hn he
  exact ⟨k,hk,ht,fun _ hi => opposite_arcs p hi⟩

/-- A sufficient tail estimate. Its hypothesis remains open. -/
theorem refutation_if_arc_failure
    (bad : ∀ k ≥ 381, ∃ i < k, ¬ CheapArc k 1 i ∧ ¬ CheapArc k 1 (i+k)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro H
  obtain ⟨N,hN⟩ := H 43 (by decide)
  obtain ⟨k,hk,_,ha⟩ := necessary_43 (le_refl 43) (Nat.succ_pos N) (hN (N+1) (by omega))
  obtain ⟨i,hi,h₁,h₂⟩ := bad k hk
  exact (ha i hi).elim h₁ h₂

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.survives_43
#print axioms OMA.S_oeis_a159629.necessary_43
#print axioms OMA.S_oeis_a159629.refutation_if_arc_failure



