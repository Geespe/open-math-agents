import Levels
import Certificates

/-! The ordered blocks admit noncyclic tests along an affine boundary.
Only a bounded prefix of the match after the last crossing is examined. -/
namespace OMA.S_oeis_a159629
open Finset

/-- At source position i the initial offset u has at most two possibilities.
For a window of H steps, stop at the end of the source word if it comes first. -/
def Along (k r q b H : ℕ) : Prop :=
  ∃ i < 2*k, ∃ u ≤ 2*r-2*k,
    (q+1)*i < q*u+b ∧ q*u+b ≤ (q+1)*(i+1) ∧
    ∃ v : ℕ → ℕ, v 0 = u ∧ Monotone v ∧
      ∀ j ≤ H, i+j < 2*k →
        v j ≤ 2*r-2*k ∧ c (k^2+1+(i+j)) = c (r^2+1+(i+j+v j)) ∧
        (0 < j → q*v j+b ≤ (q+1)*(i+j))

theorem two_candidates {q i b u v : ℕ} (hq : 0 < q)
    (hu : (q+1)*i < q*u+b) (hv : q*v+b ≤ (q+1)*(i+1)) : v ≤ u+1 := by
  rw [Nat.mul_add, Nat.mul_one] at hv
  by_contra! h
  have he := Nat.mul_le_mul_left q (show u+2 ≤ v by omega)
  rw [Nat.mul_add] at he
  omega

/-- At b=1 these are edges just on or above the line through the origin.
The parameters may depend on k. The horizon H may be chosen independently. -/
theorem along_of_packed {k r q b : ℕ} (hk : 0 < k) (hp : Packed k r)
    (hb : 0 < b) (endcap : q*(2*r-2*k)+b ≤ (q+1)*(2*k)) (H : ℕ) :
    Along k r q b H := by
  obtain ⟨u,hu,h⟩ := hp
  let S := (range (2*k)).filter fun j => (q+1)*j < q*u j+b
  have ne : S.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega), by simp only [Nat.mul_zero]; omega⟩⟩
  let i := S.max' ne
  obtain ⟨hi,hgt⟩ := mem_filter.mp (show i ∈ S from max'_mem S ne)
  have hlt := mem_range.mp hi
  have after (j : ℕ) (hj : i < j) (hn : j < 2*k) : q*u j+b ≤ (q+1)*j := by
    by_contra! he
    have : j ≤ i := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr hn,he⟩)
    omega
  have step : q*u i+b ≤ (q+1)*(i+1) := by
    by_cases hn : i+1 < 2*k
    · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (hu (Nat.le_succ i))) b)
        (after _ (Nat.lt_succ_self i) hn)
    · rw [show i+1=2*k by omega]
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (h i hlt).1) b) endcap
  refine ⟨i,hlt,u i,(h i hlt).1,hgt,step,fun j => u (i+j),rfl,
    fun _ _ hxy => hu (Nat.add_le_add_left hxy i),?_⟩
  intro j _ hj
  exact ⟨(h _ hj).1,(h _ hj).2,fun hj' => after _ (by omega) hj⟩

/-- A meeting of seed 43 or any larger seed forces a single root where
every one of the short tests succeeds, including every intercept b. -/
theorem forced_lines {m n : ℕ} (hm : 43 ≤ m) (hn : 0 < n)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ k ≥ 381, k^2 < n ∧
      ∀ q b : ℕ, 0 < b → 2*q+b ≤ 2*k → ∀ H, Along k (2*k+1) q b H := by
  have ha : (2*381+1)^2 ≤ seq (m^2) (381^2-1) := by
    have hl : seq (43^2) (381^2-1) ≤ seq (m^2) (381^2-1) :=
      seq_seed_mono _ (Nat.pow_le_pow_left hm 2)
    rw [root43_381] at hl
    exact le_trans (by decide : (2*381+1)^2 ≤ 764^2) hl
  obtain ⟨k,hk,ht,hp⟩ := packing_after (by omega : 0 < m) (by decide : 0 < 381)
    (by decide : 0 < 1) ha hn he
  refine ⟨k,hk,ht,fun q b hb hq H => along_of_packed (by omega) hp hb ?_ H⟩
  rw [show 2*(2*k+1)-2*k=2*k+2 by omega, Nat.mul_add q, Nat.add_mul, Nat.one_mul]
  omega

theorem short_obstruction
    (bad : ∀ k ≥ 381, ∃ q b : ℕ, 0 < q ∧ 0 < b ∧ 2*q+b ≤ 2*k ∧
        ¬ Along k (2*k+1) q b (12*Nat.sqrt k)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro h
  obtain ⟨N,hN⟩ := h 43 (by decide)
  obtain ⟨k,hk,_,hl⟩ := forced_lines (le_refl 43) (Nat.succ_pos N) (hN _ (by omega : N < N+1))
  obtain ⟨q,b,_,hb,hq,hno⟩ := bad k hk
  exact hno (hl q b hb hq _)

/-- A finite-range conclusion of the same theorem. -/
theorem finite_lines {L : ℕ}
    (bad : ∀ k ≥ 381, k < L → ∃ q b : ℕ, 0 < b ∧ 2*q+b ≤ 2*k ∧
        ¬ Along k (2*k+1) q b (12*Nat.sqrt k))
    {m n : ℕ} (hm : 43 ≤ m) (hn : 0 < n) (hl : n ≤ L^2) :
    seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  intro he
  obtain ⟨k,hk,ht,h⟩ := forced_lines hm hn he
  have hs : k < L := by
    by_contra! hx
    exact (not_le_of_gt ht) (hl.trans (Nat.pow_le_pow_left hx 2))
  obtain ⟨q,b,hb,hq,hno⟩ := bad k hk hs
  exact hno (h q b hb hq _)

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.two_candidates
#print axioms OMA.S_oeis_a159629.along_of_packed
#print axioms OMA.S_oeis_a159629.forced_lines
#print axioms OMA.S_oeis_a159629.short_obstruction
#print axioms OMA.S_oeis_a159629.finite_lines

