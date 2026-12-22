import OMAStatements.S_oeis_a177356

open OMA.S_oeis_a177356 (rumorSeq)

namespace A177356Finite

/-- Restarting at step `s` shifts the offset by `s`. -/
theorem restart (b n z s t : ℕ) :
    rumorSeq b n z (s + t) = rumorSeq b (n + s) (rumorSeq b n z s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (b * rumorSeq b n z (s + t)) % (s + t + 1 + n) =
      (b * rumorSeq b (n + s) (rumorSeq b n z s) t) % (t + 1 + (n + s))
    rw [ih, show s + t + 1 + n = t + 1 + (n + s) by omega]

/-- If the modulus passes through the base, the residue at that step is zero. -/
theorem zero_at_base (b n z : ℕ) (h : n < b) :
    rumorSeq b n z (b - n) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, b - n = j + 1 := ⟨b - n - 1, by omega⟩
  rw [hj, rumorSeq, show j + 1 + n = b by omega]
  simp

/-- To cover every base, every seed and every positive offset up to `N`,
it suffices to check the indicated finite set of starts at modulus `N + 1`. -/
theorem of_single_level (N : ℕ)
    (checked : ∀ b, 1 < b → b ≤ N → ∀ v, 0 < v → v ≤ N →
      ∃ t, rumorSeq b (N + 1) v t = 0) :
    ∀ b n z : ℕ, 1 < b → 0 < n → n ≤ N → ∃ t, rumorSeq b n z t = 0 := by
  intro b n z hb _ hn
  by_cases hbN : b ≤ N
  · let s := N - n
    let v := rumorSeq b n z (s + 1)
    have hmod : s + 1 + n = N + 1 := by dsimp [s]; omega
    have hlevel : n + (s + 1) = N + 1 := by omega
    have hv : v < N + 1 := by
      dsimp [v]
      rw [rumorSeq, hmod]
      exact Nat.mod_lt _ (by omega)
    by_cases hz : v = 0
    · exact ⟨s + 1, hz⟩
    · obtain ⟨t, ht⟩ := checked b hb hbN v (by omega) (by omega)
      refine ⟨s + 1 + t, ?_⟩
      rw [restart, hlevel]
      exact ht
  · exact ⟨b - n, zero_at_base b n z (by omega)⟩

/-- At the first multiple `b*k` above `N`, all states are multiples of `b`.
An exhaustive check of these states suffices for all earlier offsets. -/
theorem of_aligned_levels (N : ℕ)
    (checked : ∀ b, 1 < b → b ≤ N → ∀ u, 0 < u → u < N/b+1 →
      ∃ t, rumorSeq b (b*(N/b+1)) (b*u) t = 0) :
    ∀ b n z : ℕ, 1 < b → 0 < n → n ≤ N → ∃ t, rumorSeq b n z t = 0 := by
  intro b n z hb _ hn
  by_cases hbN : b ≤ N
  · let k := N/b+1
    let M := b*k
    have hNM : N < M := by
      have h₁ := Nat.mod_lt N (show 0 < b by omega)
      have h₂ := Nat.mod_add_div N b
      dsimp [M,k]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨j,hj⟩ : ∃ j, M-n=j+1 := ⟨M-n-1, by omega⟩
    have hmod : j+1+n=M := by omega
    let v := rumorSeq b n z (j+1)
    have hv : v < M := by
      dsimp [v]
      rw [rumorSeq,hmod]
      exact Nat.mod_lt _ (by omega)
    have hd : b ∣ v := by
      dsimp [v]
      rw [rumorSeq,hmod]
      exact (Nat.dvd_mod_iff (show b ∣ M from ⟨k,rfl⟩)).mpr (dvd_mul_right b _)
    obtain ⟨u,hu⟩ := hd
    by_cases hz : u=0
    · exact ⟨j+1,by simpa [hz] using hu⟩
    · have hlu : u < k := by
        rw [hu] at hv
        exact Nat.lt_of_mul_lt_mul_left hv
      obtain ⟨t,ht⟩ := checked b hb hbN u (by omega) hlu
      refine ⟨j+1+t,?_⟩
      rw [restart,show n+(j+1)=M by omega]
      change rumorSeq b M v t = 0
      rw [hu]
      exact ht
  · exact ⟨b-n,zero_at_base b n z (by omega)⟩

#print axioms of_aligned_levels

end A177356Finite
