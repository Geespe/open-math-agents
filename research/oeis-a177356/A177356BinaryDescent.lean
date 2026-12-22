import OMAStatements.S_oeis_a177356

namespace RumorBinaryDescent

open OMA.S_oeis_a177356 (rumorSeq)

private def advance (m x : ℕ) := (2 * x) % m

private theorem advance_small {m x : ℕ} (h : 2 * x < m) :
    advance m x = 2 * x := Nat.mod_eq_of_lt h

private theorem advance_wrap {m x : ℕ} (h : m ≤ 2 * x) (h' : 2 * x - m < m) :
    advance m x = 2 * x - m := by
  unfold advance
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h']

private theorem step (n z t : ℕ) :
    rumorSeq 2 n z (t+1) = advance (n+t+1) (rumorSeq 2 n z t) := by
  simp only [rumorSeq, advance]
  congr 1 <;> omega

/-- Starting one level earlier reaches residues 0 and 1 modulo 4 at the
next odd modulus, with a single boundary exception. -/
private theorem at_odd (k r : ℕ) (hr : r < 8*k+3) (hrem : r % 4 ≤ 1)
    (hborder : r ≠ 8*k+1) :
    ∃ y < 8*k+1, rumorSeq 2 (8*k+1) y 2 = r := by
  have eqn (y : ℕ) (hy : y ≤ 4*k) :
      rumorSeq 2 (8*k+1) y 2 = advance (8*k+3) (2*y) := by
    rw [show 2 = 1+1 by decide, step, show 1 = 0+1 by decide, step]
    change advance (8*k+3) (advance (8*k+2) y) = _
    rw [advance_small (m:=8*k+2) (x:=y) (by omega)]
  by_cases h : r % 4 = 0
  · refine ⟨r/4, by omega, ?_⟩
    rw [eqn _ (by omega), advance_small (by omega)]
    omega
  · refine ⟨(r+(8*k+3))/4, by omega, ?_⟩
    rw [eqn _ (by omega), advance_wrap (by omega) (by omega)]
    omega

/-- At the next even modulus all even residues except possibly 8k−2
have a representative from the earlier level. -/
private theorem at_even (k t : ℕ) (hk : 0 < k) (ht : t < 4*k+2) (hn : t+1 ≠ 4*k) :
    ∃ y < 8*k+1, rumorSeq 2 (8*k+1) y 3 = 2*t := by
  by_cases hrem : t % 4 ≤ 1
  · obtain ⟨y,hy,h⟩ := at_odd k t (by omega) hrem (by omega)
    refine ⟨y,hy,?_⟩
    rw [show 3 = 2+1 by decide, step, h]
    exact advance_small (by omega)
  · obtain ⟨y,hy,h⟩ := at_odd k (t+(4*k+2)) (by omega) (by omega) (by omega)
    refine ⟨y,hy,?_⟩
    rw [show 3 = 2+1 by decide, step, h, advance_wrap (by omega) (by omega)]
    omega

private theorem after_two (k x : ℕ) :
    ∃ t < 4*k+2, rumorSeq 2 (8*k+2) x 2 = 2*t := by
  let r := rumorSeq 2 (8*k+2) x 1
  have h : r < 8*k+3 := by
    dsimp [r]
    rw [step (8*k+2) x 0]
    exact Nat.mod_lt _ (by omega : 0 < 8*k+3)
  by_cases ht : r < 4*k+2
  · refine ⟨r, ht, ?_⟩
    rw [step (8*k+2) x 1]
    change advance (8*k+4) r = _
    exact advance_small (by omega)
  · refine ⟨r-(4*k+2), by omega, ?_⟩
    rw [step (8*k+2) x 1]
    change advance (8*k+4) r = _
    rw [advance_wrap (by omega) (by omega)]
    omega

/-- At each binary offset 8k+2 with k≥3, every seed coalesces after
four steps with a seed begun at the preceding offset. -/
theorem coalesces (k x : ℕ) (hk : 3 ≤ k) :
    ∃ y < 8*k+1, rumorSeq 2 (8*k+2) x 4 = rumorSeq 2 (8*k+1) y 5 := by
  obtain ⟨t, ht, hv⟩ := after_two k x
  have front :
      rumorSeq 2 (8*k+2) x 4 =
        advance (8*k+6) (advance (8*k+5) (2*t)) := by
    rw [show 4 = 3+1 by decide, step, show 3 = 2+1 by decide, step, hv]
  have back (y s : ℕ) (h : rumorSeq 2 (8*k+1) y 3 = 2*s) :
      rumorSeq 2 (8*k+1) y 5 =
        advance (8*k+6) (advance (8*k+5) (2*s)) := by
    rw [show 5 = 4+1 by decide, step, show 4 = 3+1 by decide, step, h]
  by_cases hn : t+1 = 4*k
  · obtain ⟨y, hy, h⟩ := at_even k (k-3) (by omega) (by omega) (by omega)
    refine ⟨y,hy,?_⟩
    rw [front, back _ _ h, advance_wrap (m:=8*k+5) (x:=2*t) (by omega) (by omega),
      advance_small (m:=8*k+5) (x:=2*(k-3)) (by omega),
      advance_wrap (by omega) (by omega), advance_small (by omega)]
    omega
  · obtain ⟨y, hy, h⟩ := at_even k t (by omega) ht hn
    exact ⟨y,hy,(front.trans (back _ _ h).symm)⟩

end RumorBinaryDescent

#print axioms RumorBinaryDescent.coalesces
