import OMAStatements.S_oeis_a177356

/-! At offsets close to a multiple of a large base power, different seed
residue classes cannot merge during a specified window. -/

namespace A177356ResidueProtection

open OMA.S_oeis_a177356 (rumorSeq)

private theorem certificate (b n : ℤ) (z d : ℕ → ℤ) (hb : 1 < b)
    (digit : ∀ k, |d k| ≤ b-1)
    (step : ∀ k, b*z k = z (k+1)+d k*(n+k+1)) (t : ℕ) :
    ∃ A S : ℤ, b^t*z 0 = z t+(n+2)*A+S ∧ |S|+t ≤ b^t := by
  induction t with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ t ih =>
    by_cases ht : t = 0
    · subst t
      refine ⟨d 0,-d 0,?_,?_⟩
      · change b^1*z 0 = z 1+(n+2)*d 0+(-d 0)
        rw [pow_one]
        have h := step 0
        push_cast at h
        linear_combination h
      · change |-d 0|+1 ≤ b^1
        rw [abs_neg,pow_one]
        have := digit 0
        omega
    obtain ⟨A,S,e,bound⟩ := ih
    refine ⟨b*A+d t,b*S+((t:ℤ)-1)*d t,?_,?_⟩
    · rw [pow_succ',mul_assoc,e]
      linear_combination step t
    have bpos : 0 ≤ b := by omega
    have tp : 0 ≤ (t:ℤ)-1 := by omega
    have habs : |b*S+((t:ℤ)-1)*d t| ≤ b*|S|+((t:ℤ)-1)*(b-1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg bpos, abs_mul, abs_of_nonneg tp]
      have := mul_le_mul_of_nonneg_left (digit t) tp
      omega
    have scaled := mul_le_mul_of_nonneg_left bound bpos
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    nlinarith only [scaled,habs,hb]

/-- If `n+2` is divisible by `b^(t+p)`, two normalized seeds that meet by
time `t` must agree modulo `b^p`. -/
theorem congruent_of_merge (b n x y t p : ℕ) (hb : 1 < b) (hx : x < n) (hy : y < n)
    (ht : 0 < t) (aligned : b^(t+p) ∣ n+2)
    (merge : rumorSeq b n x t = rumorSeq b n y t) :
    (b:ℤ)^p ∣ (x:ℤ)-y := by
  let q (seed k : ℕ) : ℤ := (b*rumorSeq b n seed k/(k+1+n) : ℕ)
  let z (k : ℕ) : ℤ := (rumorSeq b n x k : ℤ)-rumorSeq b n y k
  let d (k : ℕ) : ℤ := q x k-q y k
  have hb' : 1 < (b:ℤ) := by exact_mod_cast hb
  have q_bound (seed : ℕ) (hs : seed < n) (k : ℕ) : 0 ≤ q seed k ∧ q seed k < b := by
    have state : rumorSeq b n seed k < k+1+n := by
      cases k with
      | zero => simp only [rumorSeq]; omega
      | succ j =>
        rw [rumorSeq]
        exact (Nat.mod_lt _ (by omega)).trans (by omega)
    have lt : b*rumorSeq b n seed k/(k+1+n) < b :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left state (by omega))
    exact ⟨by positivity,by unfold q; exact_mod_cast lt⟩
  have digit (k : ℕ) : |d k| ≤ (b:ℤ)-1 := by
    have a := q_bound x hx k
    have c := q_bound y hy k
    apply abs_le.mpr
    dsimp [d]
    omega
  have quo (seed k : ℕ) :
      (b:ℤ)*(rumorSeq b n seed k : ℤ) = rumorSeq b n seed (k+1)+q seed k*((n:ℤ)+k+1) := by
    have h := congrArg (fun u : ℕ => (u:ℤ)) (Nat.mod_add_div (b*rumorSeq b n seed k) (k+1+n))
    dsimp [q]
    rw [rumorSeq]
    push_cast at h ⊢
    linear_combination -h
  have step (k : ℕ) : (b:ℤ)*z k = z (k+1)+d k*((n:ℤ)+k+1) := by
    dsimp [z,d]
    linear_combination quo x k - quo y k
  obtain ⟨A,S,eq,small⟩ := certificate b n z d hb' digit step t
  obtain ⟨r,hr⟩ := aligned
  have hfactor : (n:ℤ)+2 = (b:ℤ)^(t+p)*(r:ℤ) := by exact_mod_cast hr
  have end_zero : z t = 0 := by simp [z,merge]
  have start : z 0 = (x:ℤ)-y := by simp [z,rumorSeq]
  rw [end_zero, start, zero_add, hfactor, pow_add] at eq
  have divides : (b:ℤ)^t ∣ S := by
    refine ⟨(x:ℤ)-y-(b:ℤ)^p*r*A,?_⟩
    linear_combination -eq
  have hlt : |S| < (b:ℤ)^t := by omega
  have h0 : |S| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hlt
    ((dvd_abs _ _).mpr divides)
  have S0 := abs_eq_zero.mp h0
  have pos : 0 < (b:ℤ)^t := by positivity
  refine ⟨(r:ℤ)*A,mul_left_cancel₀ pos.ne' ?_⟩
  rw [S0,add_zero] at eq
  linear_combination eq

#print axioms congruent_of_merge

end A177356ResidueProtection
