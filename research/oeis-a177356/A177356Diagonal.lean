import OMAStatements.S_oeis_a177356
import A177356Symbolic

namespace RumorDiagonal

/-- A single symbolic transition at modulus 2b+t. Q is the previous power of two,
and q=2Q.  Choosing the upper endpoint of the residue interval at a negative
error keeps the recovered state in the ordinary range of remainders. -/
private theorem propagation (b t Q z S E S' E' : ℤ) (hQ : 0 < Q)
    (hM : 0 < 2*b+t) (old : Q*z=S*(2*b+t-1)+E)
    (herr : E'=t*(S-E)) (hsmall : |E'| < 2*b+t)
    (hs : S' = if (2*b*S+E-S) % (2*Q) = 0 ∧ E' < 0
                then 2*Q else (2*b*S+E-S) % (2*Q)) :
    (2*Q)*((b*z) % (2*b+t))=S'*(2*b+t)+E' := by
  let M := 2*b+t
  let q := 2*Q
  let U := 2*b*S+E-S
  have hq : 0 < q := by dsimp [q]; omega
  change |E'| < M at hsmall
  obtain ⟨hl,hu⟩ := abs_lt.mp hsmall
  change S' = if U % q = 0 ∧ E' < 0 then q else U % q at hs
  have hrem := Int.emod_nonneg U hq.ne'
  have hlt := Int.emod_lt_of_pos U hq
  have hsm : S' ≡ U [ZMOD q] := by
    split at hs
    · rename_i h
      simp only [Int.ModEq, hs, Int.emod_self, h.1]
    · rw [hs]; exact Int.mod_modEq _ _
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hsm
  have hm : S'*M+E' ≡ q*(b*z) [ZMOD q*M] := by
    apply Int.modEq_iff_dvd.mpr
    use d
    calc
      q*(b*z)-(S'*M+E') = (U-S')*M := by
        dsimp [q,U,M]
        rw [herr]
        linear_combination 2*b*old
      _ = q*M*d := by rw [hd]; ring
  have hbounds : 0 ≤ S'*M+E' ∧ S'*M+E' < q*M := by
    by_cases hzero : U%q = 0
    · by_cases hneg : E' < 0
      · simp [hzero,hneg] at hs
        rw [hs]
        constructor
        · have := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) hM.le
          linarith
        · omega
      · simp [hzero,hneg] at hs
        rw [hs, zero_mul, zero_add]
        have := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) hM.le
        constructor <;> linarith
    · simp [hzero] at hs
      have hl' : 1 ≤ S' := by omega
      have hu' : S'+1 ≤ q := by omega
      have ha := mul_le_mul_of_nonneg_right hl' hM.le
      have hb := mul_le_mul_of_nonneg_right hu' hM.le
      constructor <;> nlinarith
  exact (show S'*M+E'=q*((b*z)%M) by
    simpa only [Int.emod_eq_of_lt hbounds.1 hbounds.2,
      Int.mul_emod_mul_of_pos _ _ hq] using hm.eq).symm

open RumorSymbolic OMA.S_oeis_a177356

private theorem q_next (k : ℕ) : Q (k+1) = 2*Q k := by
  simp only [Q, pow_succ _ (k+1), mul_comm]

/-- In the stated range the symbolic coefficients recover the actual state. -/
theorem state_formula (b t : ℕ) (h : 16*t.factorial < 2*b) :
    Q t * (rumorSeq b (2*b) b t : ℤ) =
      (coeff b t).1*(2*(b : ℤ)+t)+(coeff b t).2 := by
  induction t with
  | zero => simp [Q, coeff, rumorSeq]
  | succ k ih =>
    have h' : 16*k.factorial < 2*b :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.factorial_le (by omega : k ≤ k+1))) h
    have ih' := ih h'
    have hZ : (16 : ℤ)*((k+1).factorial : ℤ) < 2*b := by exact_mod_cast h
    have old : Q k * (rumorSeq b (2*b) b k : ℤ) =
        (coeff b k).1*(2*(b : ℤ)+((k : ℤ)+1)-1)+(coeff b k).2 := by
      simpa only [add_sub_cancel_right, ← add_assoc] using ih'
    have hstep := propagation (b : ℤ) ((k : ℤ)+1) (Q k) (rumorSeq b (2*b) b k)
      (coeff b k).1 (coeff b k).2 (coeff b (k+1)).1 (coeff b (k+1)).2
      (by unfold Q; positivity) (by positivity) old rfl
      (by linarith [error_bound b (k+1), show (0 : ℤ) ≤ k by positivity])
      (by simp only [coeff, advance, q_next])
    rw [rumorSeq]
    push_cast
    rw [q_next]
    simpa only [add_assoc, add_comm, add_left_comm] using hstep

/-- For every sufficiently large base, the state b at modulus 2b remains
positive through the prescribed time horizon T. -/
theorem diagonal_delay (b T : ℕ) (h : 16*T.factorial < 2*b) :
    ∀ k ≤ T, rumorSeq b (2*b) b k ≠ 0 := by
  intro k hk hz
  have h' : 16*k.factorial < 2*b :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.factorial_le hk)) h
  have hi : (16 : ℤ)*(k.factorial : ℤ) < 2*b := by exact_mod_cast h'
  have he := state_formula b k h'
  rw [hz] at he
  simp only [Nat.cast_zero, mul_zero] at he
  have Mpos : 0 < 2*(b : ℤ)+k := by
    have := Nat.factorial_pos k
    omega
  have hsmall : |(coeff b k).2| < 2*(b : ℤ)+k := by
    linarith [error_bound b k, show (0 : ℤ) ≤ k by positivity]
  have ⟨hl, _⟩ := abs_lt.mp hsmall
  have hs := (slope_bounds b k).1
  have hzero : (coeff b k).1 = 0 := by
    by_contra hh
    have h1 : 1 ≤ (coeff b k).1 := by omega
    have := mul_le_mul_of_nonneg_right h1 Mpos.le
    linarith
  have hezero : (coeff b k).2 = 0 := by simpa [hzero] using he.symm
  exact nonzero_pair b k (Prod.ext hzero hezero)

end RumorDiagonal
