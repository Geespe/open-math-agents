import Lines
namespace OMA.S_oeis_a159629

/-- A square-root length test. The first target index is one of two specified
values for each source i. Every prefix must fit at rate exactly two. -/
def DoubleWindow (k q t : ℕ) : Prop :=
  ∃ i : ℕ, i+q < 2*k ∧ ∃ v : ℕ → ℕ, Monotone v ∧
    i+i/q ≤ v 0+t ∧ v 0+t ≤ i+i/q+1 ∧
    ∀ j ≤ q, v j ≤ 2*k+2 ∧ v j ≤ v 0+j ∧
      c (k^2+1+(i+j)) = c ((2*k+1)^2+1+(i+j+v j))

theorem double_of_packed {k q t : ℕ} (hp : Packed k (2*k+1)) (h : q^2 ≤ k)
    (ht : t+4 ≤ q) : DoubleWindow k q t := by
  have hq : 0 < q := by omega
  have hk : 0 < k := lt_of_lt_of_le (pow_pos hq _) h
  have hd : 2*(2*k+1)-2*k = 2*k+2 := by omega
  have key : q*(2*k+2)+(q*t+1)+(q+1)*q ≤ (q+1)*(2*k) := by
    have := Nat.mul_le_mul_left q ht
    nlinarith only [this,h,hq]
  have endcap : q*(2*(2*k+1)-2*k)+(q*t+1) ≤ (q+1)*(2*k) := by rw [hd];omega
  obtain ⟨i,_,u,hu,h₁,h₂,v,hv,hm,hc⟩ :=
    along_of_packed (q:=q) (b:=q*t+1) hk hp (by omega) endcap q
  rw [hd] at hu
  have hi : i+q < 2*k := by
    have hmul := Nat.mul_le_mul_left q hu
    by_contra! hn
    have := Nat.mul_le_mul_left (q+1) hn
    rw [Nat.mul_add (q+1) i] at this
    omega
  have lo : i+i/q ≤ u+t := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Nat.mul_add, Nat.mul_add q u]
    rw [Nat.add_mul, Nat.one_mul] at h₁
    have := Nat.mul_div_le i q
    omega
  have up : u+t ≤ i+i/q+1 := by
    by_contra! he
    have hu' := Nat.mul_le_mul_left q (show i+i/q+2 ≤ u+t by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add q u] at hu'
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h₂
    have := Nat.mod_add_div i q
    have hh := Nat.mod_lt i hq
    omega
  refine ⟨i,hi,v,hm,by rw [hv];exact lo,by rw [hv];exact up,?_⟩
  intro j hj
  obtain ⟨hcap,he,hcost⟩ := hc j hj (by omega)
  rw [hd] at hcap
  refine ⟨hcap,?_,he⟩
  by_cases hz : j=0
  · rw [hz,Nat.add_zero]
  have hc' := hcost (by omega)
  rw [Nat.mul_add, Nat.add_mul q 1 j, Nat.one_mul] at hc'
  rw [hv]
  by_contra! he'
  have hmul := Nat.mul_le_mul_left q (show u+j+1 ≤ v j by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at hmul
  omega

/-- At each of arbitrarily large common roots all q-3 tests are required,
with q the integer square root of k. -/
theorem double_unbounded (h : type_of% @OMA.S_oeis_a159629.main) (K : ℕ) :
    ∃ k ≥ K, ∀ t : ℕ, t+4 ≤ Nat.sqrt k → DoubleWindow k (Nat.sqrt k) t := by
  obtain ⟨k,hk,hp⟩ := packings_unbounded h 1 (by decide) K
  exact ⟨k,hk,fun _ ht => double_of_packed hp (by rw [pow_two]; exact Nat.sqrt_le k) ht⟩

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.double_of_packed
#print axioms OMA.S_oeis_a159629.double_unbounded

