import OMAStatements.S_oeis_a159629

/-!
# Partial results on Shevelev's conjecture, OEIS A159629

The main theorem remains open. The unconditional theorems are
`growth_log`, `fit_budget`, `quotas_of_fit` and `crossing_chain`.
The theorem `quota_refutation` explicitly requires an unproved hypothesis.
All indices used as arguments of `seq` are zero-based.
-/

-- Foundational lemmas through seq_seed_square_lower
-- by @anywheredoor, Left to Solve notes 863398-863400.
-- Uses note #863398
-- Uses note #863399
-- Uses note #863400

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/proofs/oeis-a003679.R2.H1.lean#L36-L278 (via LTS Wiki)
-- Dirichlet proof of the three-square theorem, as in the source above.
namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end ThreeSquares

namespace OMA.S_oeis_a159629

private def Represents (n k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, ∑ i, (f i) ^ 2 = n

private theorem represents_four (n : ℕ) : Represents n 4 := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : Represents n (c n) := by
  exact @Nat.sInf_mem {k : ℕ | Represents n k} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : Represents n k) : c n ≤ k :=
  Nat.sInf_le h

theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

theorem c_eq_zero_iff (n : ℕ) : c n = 0 ↔ n = 0 := by
  constructor
  · intro hn
    obtain ⟨f, hf⟩ := hn ▸ represents_c n
    simpa using hf.symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (c_le ⟨Fin.elim0, by simp⟩)

theorem c_eq_one_iff (n : ℕ) : c n = 1 ↔ ∃ r : ℕ, 0 < r ∧ r ^ 2 = n := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h ▸ represents_c n
    refine ⟨f 0, ?_, ?_⟩
    · by_contra! hz
      have hn : n = 0 := by simpa [Fin.sum_univ_one, Nat.eq_zero_of_le_zero hz] using hf.symm
      have := (c_eq_zero_iff n).mpr hn
      omega
    · simpa [Fin.sum_univ_one] using hf
  · rintro ⟨r, hr, rfl⟩
    have hle : c (r ^ 2) ≤ 1 := c_le ⟨fun _ => r, by simp⟩
    have hne : c (r ^ 2) ≠ 0 := fun h => by
      have := (c_eq_zero_iff (r ^ 2)).mp h
      exact (pow_ne_zero _ (by omega : r ≠ 0)) this
    omega

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : Represents n k) : Represents (4*n) k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : Represents (4*n) k) :
    Represents n k := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

theorem c_four_pow_mul (j n : ℕ) : c (4^j*n) = c n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, c_four_mul, ih]

theorem c_class_unbounded {n : ℕ} (hn : 0 < n) (L : ℕ) :
    ∃ l : ℕ, L < l ∧ c l = c n := by
  refine ⟨4^(L+1)*n, ?_, c_four_pow_mul _ _⟩
  have hp : L+1 ≤ 4^(L+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hm : 4^(L+1) ≤ 4^(L+1)*n := Nat.le_mul_of_pos_right _ hn
  omega


end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629

theorem seq_next_mem (s k : ℕ) :
    seq s k < seq s (k+1) ∧ c (seq s (k+1)) = c (k+2) := by
  rw [seq]
  exact @Nat.sInf_mem {l : ℕ | seq s k < l ∧ c l = c (k+2)}
    (c_class_unbounded (by omega) (seq s k))

theorem seq_next_min {s k l : ℕ} (h : seq s k < l) (hc : c l = c (k+2)) :
    seq s (k+1) ≤ l := by
  rw [seq]
  exact @Nat.sInf_le {l : ℕ | seq s k < l ∧ c l = c (k+2)} l ⟨h, hc⟩

theorem seq_strictMono (s : ℕ) : StrictMono (seq s) :=
  strictMono_nat_of_lt_succ fun k => (seq_next_mem s k).1

theorem seq_seed_mono (k : ℕ) : Monotone fun s => seq s k := by
  induction k with
  | zero => intro a b hab; exact hab
  | succ k ih =>
    intro a b hab
    obtain ⟨hlt, hc⟩ := seq_next_mem b k
    exact seq_next_min ((ih hab).trans_lt hlt) hc

theorem seq_eq_of_eq_later {a b k j : ℕ} (h : seq a k = seq b k) (hkj : k ≤ j) :
    seq a j = seq b j := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [seq, seq, ih]

theorem seq_eventually_eq_iff_square_hit (a b : ℕ) :
    (∃ N : ℕ, ∀ n : ℕ, N < n → seq a (n-1) = seq b (n-1)) ↔
    ∃ k : ℕ, 0 < k ∧ seq a (k^2-1) = seq b (k^2-1) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N+1, by omega, hN _ ?_⟩
    have hpow : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by decide) (N+1)
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k^2, fun n hn => seq_eq_of_eq_later hk (by omega)⟩

theorem seq_color_of_square_seed {m : ℕ} (hm : 0 < m) (k : ℕ) :
    c (seq (m^2) k) = c (k+1) := by
  cases k with
  | zero =>
    have hm' : c (m^2) = 1 := (c_eq_one_iff _).mpr ⟨m, hm, rfl⟩
    have h1 : c 1 = 1 := (c_eq_one_iff _).mpr ⟨1, by decide, by decide⟩
    simpa [seq, h1] using hm'
  | succ k => exact (seq_next_mem _ _).2

theorem seq_square_at_square {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧ r^2 = seq (m^2) (k^2-1) := by
  have hk' : 0 < k^2 := by positivity
  have hc := seq_color_of_square_seed hm (k^2-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2), (c_eq_one_iff _).mpr ⟨k, hk, rfl⟩] at hc
  exact (c_eq_one_iff _).mp hc

theorem seq_linear_barrier {s k j : ℕ} (h : seq s k ≤ 4*(k+1)) (hkj : k ≤ j) :
    seq s j ≤ 4*(j+1) := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact seq_next_min (by omega) (c_four_mul (j+2))

theorem seq_base_upper (k : ℕ) : seq 4 k ≤ 4*(k+1) :=
  seq_linear_barrier (k := 0) (by decide) (Nat.zero_le k)

theorem seq_seed_square_lower (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (m+k-1)^2 ≤ seq (m^2) (k^2-1) := by
  induction k, (show 1 ≤ k by omega) using Nat.le_induction with
  | base => simp [seq]
  | succ k hprev ih =>
    obtain ⟨u, _, hu⟩ := seq_square_at_square hm (k := k) (by omega)

    obtain ⟨v, _, hv⟩ := seq_square_at_square hm (k := k+1) (by omega)
    have hindices : k^2-1 < (k+1)^2-1 := by
      have hp : 0 < k^2 := by positivity
      have hx : k^2 < (k+1)^2 := by gcongr; omega
      omega
    have hstrict := seq_strictMono (m^2) hindices
    rw [← hu, ← hv] at hstrict
    rw [← hu] at ih
    have huv : u < v := by
      by_contra! h
      exact (not_le_of_gt hstrict) (Nat.pow_le_pow_left h 2)
    have hmu : m+k-1 ≤ u := by
      by_contra! h
      have ht : u^2 < (m+k-1)^2 := by gcongr
      exact (not_le_of_gt ht) (ih (by omega))
    rw [← hv]
    exact Nat.pow_le_pow_left (by omega) 2

/-! A one-sided obstruction, independent of either sequence's early values. -/

/-- The word of interior colors between k² and (k+1)² can be read in order
    strictly between r² and (r+1)². Values past 2k+1 are unconstrained
    apart from strict increase, so this is a finite subsequence test. -/
def Fits (k r : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ r^2 ≤ f 0 ∧ f (2*k+1) ≤ (r+1)^2 ∧
    ∀ j ≤ 2*k, 0 < j → c (f j) = c (k^2+j)

/-! ## Bounding the length covered by a set of offsets -/

private theorem seven_large {n : ℕ} (hn : n % 8 = 7) : 3 < c n := by
  have bad (x y z : ℕ) : x^2+y^2+z^2 ≠ n := by
    intro he
    have sq (a : ℕ) : a^2%8 = 0 ∨ a^2%8 = 1 ∨ a^2%8 = 4 := by
      have chk : ∀ a : Fin 8, a.val^2%8 = 0 ∨ a.val^2%8 = 1 ∨ a.val^2%8 = 4 := by decide
      rw [Nat.pow_mod]
      exact chk ⟨a%8,by omega⟩
    have hx := sq x
    have hy := sq y
    have hz := sq z
    omega
  by_contra! h
  have rep := @Nat.sInf_mem {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}
    (by
      obtain ⟨a,b,u,v,hv⟩ := Nat.sum_four_squares n
      exact ⟨4, ![a,b,u,v], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hv⟩)
  change ∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n at rep
  generalize c n = k at h rep
  obtain ⟨f,hf⟩ := rep
  interval_cases k
  · simp at hf
    omega
  · exact bad (f 0) 0 0 (by simpa [Fin.sum_univ_succ] using hf)
  · exact bad (f 0) (f 1) 0 (by simpa [Fin.sum_univ_succ] using hf)
  · exact bad (f 0) (f 1) (f 2) (by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hf)

private theorem small {n : ℕ} (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) : c n ≤ 3 := by
  have hn : ¬ ∃ a b : ℕ, n = 4^a*(8*b+7) := by
    rintro ⟨a,b,rfl⟩
    cases a with
    | zero => omega
    | succ a => rw [pow_succ', mul_assoc] at h4; omega
  obtain ⟨x,y,z,he⟩ := ThreeSquares.three_squares n hn
  exact @Nat.sInf_le {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n} 3
    ⟨![x,y,z], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using he⟩

theorem offset_mod_four {x d : ℕ}
    (h : ∀ j < 8, c (x+j) = c (x+j+d)) : d % 4 = 0 := by
  have a := h (7-x%8) (by omega)
  have b := h (7-(x+d)%8) (by omega)
  have ha := seven_large (n := x+(7-x%8)) (by omega)
  have hb := seven_large (n := x+(7-(x+d)%8)+d) (by omega)
  by_contra hd
  by_cases h₁ : (x+(7-x%8)+d)%4 = 0
  · have hl := small (n := x+(7-(x+d)%8)) (by omega) (by omega)
    omega
  · have hl := small h₁ (by omega)
    omega

/-- A prefix sum for the number of positions available at each offset. -/
def capacity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, n => 8*(n-n/4) + 4 * capacity q (n/4)

theorem capacity_mono (q : ℕ) : Monotone (capacity q) := by
  induction q with
  | zero => intro x y _; simp [capacity]
  | succ q ih =>
    intro x y h
    rw [capacity,capacity]
    have := ih (show x/4 ≤ y/4 by omega)
    omega

theorem capacity_bound (q n : ℕ) : capacity q n ≤ (6*q+2)*n := by
  induction q generalizing n with
  | zero => simp [capacity]
  | succ q ih =>
    rw [capacity]
    have hh := ih (n/4)
    have hm := Nat.mul_le_mul_left (6*q) (show 4*(n/4) ≤ n by omega)
    have hsub : n-n/4+n/4 = n := by omega
    nlinarith only [hsub, hh, hm]

/-- If the offset is not divisible by 4^q, its run is shorter than
the corresponding jump of the prefix sum. -/
theorem constant_run {q d x l : ℕ} (hd : ¬ 4^q ∣ d)
    (h : ∀ j < l, c (x+j) = c (x+j+d)) :
    l + capacity q (d-1) < capacity q d := by
  induction q generalizing d x l with
  | zero => simp at hd
  | succ q ih =>
    rw [capacity,capacity]
    by_cases hm : d % 4 = 0
    · have hp : 0 < d := Nat.pos_of_ne_zero (fun he => hd (he ▸ dvd_zero _))
      have hn : ¬ 4^q ∣ d/4 := by
        rintro ⟨t,ht⟩
        apply hd
        exact ⟨t, by rw [pow_succ',mul_assoc,← ht]; omega⟩
      have hs : ∀ j < l/4, c ((x+3)/4+j) = c ((x+3)/4+j+d/4) := by
        intro j hj
        rw [← c_four_mul ((x+3)/4+j), ← c_four_mul ((x+3)/4+j+d/4)]
        let i := 4*((x+3)/4+j)-x
        convert h i (by dsimp [i]; omega) using 2 <;> dsimp [i] <;> omega
      have hh := ih hn hs
      rw [show (d-1)/4 = d/4-1 by omega]
      omega
    · have hl : l < 8 := by
        by_contra! hh
        exact hm (offset_mod_four (x := x) (fun j hj => h j (by omega)))
      rw [show (d-1)/4 = d/4 by omega]
      omega

/-- Allow offsets in (a,b], with the multiples of 4^q excluded.
Monotonicity permits at most one run per offset. -/
theorem offset_budget {q a b x l : ℕ} {D : ℕ → ℕ} (hab : a ≤ b)
    (mono : Monotone D)
    (h : ∀ j < l, a < D j ∧ D j ≤ b ∧ ¬ 4^q ∣ D j ∧ c (x+j) = c (x+j+D j)) :
    l + capacity q a ≤ capacity q b := by
  induction b, hab using Nat.le_induction generalizing l with
  | base =>
    by_cases hl : l = 0
    · simp [hl]
    · have := h 0 (by omega); omega
  | succ b hab ih =>
    let S := {j : ℕ | l ≤ j ∨ b < D j}
    let t := sInf S
    have ht : l ≤ t ∨ b < D t := @Nat.sInf_mem S ⟨l, Or.inl le_rfl⟩
    have htl : t ≤ l := @Nat.sInf_le S l (Or.inl le_rfl)
    have hp := ih (l := t) (by
      intro j hj
      obtain ⟨hl,_,hd,hc⟩ := h j (by omega)
      exact ⟨hl, le_of_not_gt (fun hh => Nat.not_le_of_lt hj
        (@Nat.sInf_le S j (Or.inr hh))), hd,hc⟩)
    by_cases he : l ≤ t
    · have := capacity_mono q (show b ≤ b+1 by omega)
      omega
    have eq (j : ℕ) (hj : j < l-t) : D (t+j) = b+1 := by
      have := mono (show t ≤ t+j by omega)
      have := (h (t+j) (by omega)).2.1
      omega
    have hn := (h t (by omega)).2.2.1
    have e := eq 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e] at hn
    have hh := constant_run (x := x+t) (l := l-t) hn (by
      intro j hj
      have hc := (h (t+j) (by omega)).2.2.2
      rwa [eq j hj, ← Nat.add_assoc] at hc)
    simp only [Nat.add_sub_cancel] at hh
    omega



private theorem shift_mono {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) :
    Monotone (fun j => f j - (x+j)) := by
  apply monotone_nat_of_le_succ
  intro i
  have := hf (show i < i+1 by omega)
  omega

/-- A lower bound for every embedding of an initial interval,
    wherever the embedding begins above 1. -/
theorem displacement_budget {f : ℕ → ℕ} {n q : ℕ}
    (hf : StrictMono f) (hs : 1 < f 0)
    (hc : ∀ j < n, c (f j) = c (j+1))
    (hq : f (n-1) - n < 4^q) :
    n ≤ capacity q (f (n-1) - n) := by
  let D := fun j => f j - (1+j)
  have hm : Monotone D := shift_mono hf 1
  have hb := offset_budget (q := q) (x := 1) (l := n) (a := 0)
    (b := f (n-1)-n) (Nat.zero_le _) hm (by
      intro j hj
      have hp : 0 < D j :=
        lt_of_lt_of_le (by dsimp [D]; omega : 0 < D 0) (hm (Nat.zero_le j))
      have hu : D j ≤ f (n-1)-n := by
        have hx := hm (show j ≤ n-1 by omega)
        dsimp only [D] at hx ⊢
        rw [show 1+(n-1) = n by omega] at hx
        exact hx
      refine ⟨hp, hu, fun hz => ?_, ?_⟩
      · have := Nat.le_of_dvd hp hz
        omega
      · have he : 1+j+D j = f j := by dsimp [D] at hp ⊢; omega
        rw [he, hc j hj, Nat.add_comm])
  omega

/-- Quantitative separation of all nonidentity square-seeded walks
    from the identity. The bound is uniform in the starting root. -/
theorem growth {m n q : ℕ} (hm : 2 ≤ m) (hq : n < 4^q) :
    n ≤ (6*q+2)*(seq (m^2) (n-1)-n) := by
  by_cases h : seq (m^2) (n-1)-n < 4^q
  · have hs : 1 < seq (m^2) 0 := by rw [seq]; nlinarith
    exact (displacement_budget (seq_strictMono _) hs
      (fun j _ => seq_color_of_square_seed (by omega : 0 < m) j) h).trans
      (capacity_bound _ _)
  · exact (show n ≤ seq (m^2) (n-1)-n by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))

theorem growth_log (m n : ℕ) (hm : 2 ≤ m) :
    n ≤ (6*Nat.log 4 n + 8)*(seq (m^2) (n-1)-n) := by
  have hh := growth (n := n) hm (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n)
  rwa [show 6*(Nat.log 4 n+1)+2 = 6*Nat.log 4 n + 8 by ring] at hh

/-- A finite, purely arithmetic restriction on a one-block fit.
    It can be applied at any scale. -/
theorem fit_budget {k r q : ℕ} (hkr : k < r) (h : Fits k r)
    (avoid : ∀ d, r^2-k^2 ≤ d → d ≤ (r+1)^2-(k+1)^2 → ¬ 4^q ∣ d) :
    2*k + capacity q (r^2-k^2-1) ≤ capacity q ((r+1)^2-(k+1)^2) := by
  obtain ⟨f,hf,ha,hb,hc⟩ := h
  let E := fun j => f j - (k^2+j)
  have hm : Monotone E := shift_mono hf (k^2)
  have he : k^2 < r^2 := by nlinarith
  have he' : (k+1)^2 = k^2+(2*k+1) := by ring
  have hab : r^2-k^2-1 ≤ (r+1)^2-(k+1)^2 := by
    rw [he', show (r+1)^2 = r^2+2*r+1 by ring]; omega
  apply offset_budget (x := k^2+1) (D := fun j => E (j+1)) hab
    (fun i j hij => hm (Nat.succ_le_succ hij))
  intro j hj
  have lo := hm (show 0 ≤ j+1 by omega)
  have up := hm (show j+1 ≤ 2*k+1 by omega)
  dsimp only [E] at lo up ⊢
  refine ⟨by omega, by omega, avoid _ (by omega) (by omega), ?_⟩
  rw [show k^2+1+j+(f (j+1)-(k^2+(j+1))) = f (j+1) by omega, hc _ (by omega) (by omega)]
  congr 1
  omega

/-! ## Crossing a square boundary and counting individual gaps -/

theorem above_next_square {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : r^2 ≤ seq (m^2) (k^2-1)) (hno : ¬ Fits k r) :
    (r+2)^2 ≤ seq (m^2) ((k+1)^2-1) := by
  have hp : 0 < k^2 := pow_pos hk _
  have hind : k^2-1+(2*k+1) = (k+1)^2-1 := by
    have he : (k+1)^2 = k^2+2*k+1 := by ring
    omega
  have high : (r+1)^2 < seq (m^2) ((k+1)^2-1) := by
    by_contra! low
    apply hno
    refine ⟨fun j => seq (m^2) (k^2-1+j), ?_, h, ?_, ?_⟩
    · intro i j hij
      exact seq_strictMono _ (Nat.add_lt_add_left hij _)
    · simpa only [hind] using low
    · intro j _ _
      exact (seq_color_of_square_seed hm (k^2-1+j)).trans
        (congrArg c (by omega))
  obtain ⟨q, _, hq⟩ := seq_square_at_square hm (k := k+1) (by omega)
  rw [← hq] at high ⊢
  apply Nat.pow_le_pow_left
  by_contra! small
  exact (not_le_of_gt high) (Nat.pow_le_pow_left (by omega : q ≤ r+1) 2)

/-- A finite range of failed subsequence tests rules out a meeting at
    every earlier positive index, even between square indices. -/
theorem no_meeting_through {K L d m : ℕ} (hK : 0 < K) (hd : 0 < d)
    (hKL : K ≤ L) (hm : 0 < m) (hinit : (2*K+d)^2 ≤ seq (m^2) (K^2-1))
    (hno : ∀ k, K ≤ k → k < L → ¬ Fits k (2*k+d)) :
    ∀ n, 0 < n → n ≤ L^2 → seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  have lower : ∀ k, K ≤ k → k ≤ L → (2*k+d)^2 ≤ seq (m^2) (k^2-1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact hinit
    | succ k hk ih =>
      intro hL
      rw [show 2*(k+1)+d = (2*k+d)+2 by omega]
      exact above_next_square hm (by omega) (ih (by omega)) (hno k hk (by omega))
  have hpos : 0 < L^2 := pow_pos (by omega) _
  have hbig := lower L hKL le_rfl
  have hsmall := seq_base_upper (L^2-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L^2)] at hsmall
  have hgap : 4*L^2 < (2*L+d)^2 := by
    rw [show 4*L^2 = (2*L)^2 by ring]
    gcongr
    omega
  intro n _ hn heq
  have := seq_eq_of_eq_later heq (j := L^2-1) (by omega)
  omega

/-- Once K is known, any seed root at least K+d+1 works. -/
theorem never_meets {K d m : ℕ} (hK : 0 < K) (hd : 0 < d)
    (hm : K+d+1 ≤ m) (hno : ∀ k ≥ K, ¬ Fits k (2*k+d)) :
    ∀ n > 0, seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  have hinit : (2*K+d)^2 ≤ seq (m^2) (K^2-1) :=
    (Nat.pow_le_pow_left (by omega : 2*K+d ≤ m+K-1) 2).trans
      (seq_seed_square_lower m K (by omega) hK)
  intro n hn
  apply no_meeting_through (L := K+n) hK hd (by omega) (by omega) hinit
    (fun k hk _ => hno k hk) n hn
  exact (Nat.le_add_left n K).trans (Nat.le_self_pow (by decide) (K+n))

theorem barrier_disproof
    (hno : ∃ d > 0, ∃ K : ℕ, ∀ k ≥ K, ¬ Fits k (2*k+d)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  rintro hmain
  obtain ⟨d, hd, K, h⟩ := hno
  obtain ⟨N, hN⟩ := hmain (K+1+d+1) (by omega)
  exact never_meets (K := K+1) (by omega) hd le_rfl
    (fun k hk => h k (by omega)) (N+1) (by omega) (hN (N+1) (by omega))

theorem fits_unbounded_of_main (h : type_of% @OMA.S_oeis_a159629.main)
    (d : ℕ) (hd : 0 < d) (K : ℕ) : ∃ k ≥ K, Fits k (2*k+d) := by
  by_contra! hno
  exact barrier_disproof ⟨d, hd, K, hno⟩ h

/-- Only the endpoints and occurrences of label 2 are retained. -/
def pin (k i : ℕ) : Prop :=
  i = 0 ∨ i = 2*k+1 ∨ (0 < i ∧ i ≤ 2*k ∧ c (k^2+i) = 2)

noncomputable def tally (x i j z : ℕ) : ℕ :=
  ((Finset.Ioo i j).filter (fun t => c (x+t) = z)).card

/-- A relaxed test. The function gives absolute target locations only at pins.
The other values are irrelevant. At the two outer pins one may always
enlarge the available interval to the full target block. -/
def Quotas (k r : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, r^2 ≤ p 0 ∧ p (2*k+1) ≤ (r+1)^2 ∧
    (∀ i, 0 < i → i ≤ 2*k → c (k^2+i) = 2 → c (p i) = 2) ∧
    ∀ i j, pin k i → pin k j → i < j →
      p i < p j ∧ ∀ z, z = 3 ∨ z = 4 → tally (k^2) i j z ≤ tally 0 (p i) (p j) z

theorem quotas_of_fit {k r : ℕ} (h : Fits k r) : Quotas k r := by
  obtain ⟨f,hf,ha,hb,hc⟩ := h
  refine ⟨f,ha,hb,fun i hi hu he => (hc i hu hi).trans he, ?_⟩
  intro i j _ hj hij
  refine ⟨hf hij, ?_⟩
  intro z _
  have hj' : j ≤ 2*k+1 := by unfold pin at hj; omega
  unfold tally
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    obtain ⟨ht,hz⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi,hj⟩ := Finset.mem_Ioo.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hf hi,hf hj⟩, by
      rw [zero_add,hc t (by omega) (by omega),hz]⟩
  · exact hf.injective.injOn

/-- Crossing the boundary requires passing the count test.
No order information about the 3s and 4s within a gap is required. -/
theorem quotas_unbounded (h : type_of% @OMA.S_oeis_a159629.main)
    (d : ℕ) (hd : 0 < d) (K : ℕ) : ∃ k ≥ K, Quotas k (2*k+d) := by
  obtain ⟨k,hk,he⟩ := fits_unbounded_of_main h d hd K
  exact ⟨k,hk,quotas_of_fit he⟩

theorem quota_separation {K d : ℕ} (hk : 0 < K) (hd : 0 < d)
    (h : ∀ k ≥ K, ¬ Quotas k (2*k+d)) :
    ∀ m ≥ K+d+1, ∀ n > 0, seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  intro m hm
  exact never_meets hk hd hm (fun k h' he => h k h' (quotas_of_fit he))

theorem quota_refutation
    (h : ∃ d > 0, ∃ K, ∀ k ≥ K, ¬ Quotas k (2*k+d)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  rintro hn
  obtain ⟨d,hd,K,hK⟩ := h
  obtain ⟨k,hk,he⟩ := quotas_unbounded hn d hd K
  exact hK k hk he

/-- If the two walks meet, there must be a strictly descending list of
levels, each crossed in a different block before the meeting. -/
theorem crossing_chain {m n : ℕ} (hm : 2 < m) (hn : 0 < n)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ t : ℕ → ℕ,
      (∀ d, 0 < d → d+2 ≤ m →
        0 < t d ∧ (t d)^2 < n ∧ Fits (t d) (2*t d+d) ∧ Quotas (t d) (2*t d+d)) ∧
      ∀ d e, 0 < d → d < e → e+2 ≤ m → t e < t d := by
  let v (k : ℕ) := seq (m^2) (k^2-1)
  let S (d : ℕ) := {k : ℕ | 0 < k ∧ v k < (2*k+d)^2}
  let t (d : ℕ) := sInf (S d) - 1
  have late (d k : ℕ) (hd : 0 < d) (hkn : n ≤ k^2) : k ∈ S d := by
    have hk : 0 < k := by
      by_contra! h
      have h0 : k = 0 := by omega
      rw [h0] at hkn
      norm_num at hkn
      omega
    refine ⟨hk, ?_⟩
    dsimp only [v]
    rw [seq_eq_of_eq_later he (show n-1 ≤ k^2-1 by omega)]
    have hl := seq_base_upper (k^2-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2)] at hl
    exact hl.trans_lt (by nlinarith)
  have cross (d : ℕ) (hd : 0 < d) (hu : d+2 ≤ m) :
      0 < t d ∧ (t d)^2 < n ∧ (2*t d+d)^2 ≤ v (t d) ∧
      v (t d+1) < (2*(t d+1)+d)^2 := by
    have hmem := @Nat.sInf_mem (S d)
      ⟨n,late d n hd (Nat.le_self_pow (by decide) n)⟩
    obtain ⟨hp,hlt⟩ := hmem
    have hbig : 1 < sInf (S d) := by
      by_contra! hs
      rw [show sInf (S d) = 1 by omega] at hlt
      change m^2 < (2*1+d)^2 at hlt
      exact (not_le_of_gt hlt) (Nat.pow_le_pow_left (by omega) 2)
    have ht : 0 < t d := by dsimp [t]; omega
    have hbad : t d ∉ S d := by
      intro hx
      have hi := Nat.sInf_le hx
      dsimp only [t] at hi
      omega
    refine ⟨ht, lt_of_not_ge (fun hx => hbad (late d (t d) hd hx)),
      le_of_not_gt (fun hx => hbad ⟨ht,hx⟩), ?_⟩
    rwa [show t d+1 = sInf (S d) by dsimp [t]; omega]
  refine ⟨t, ?_, ?_⟩
  · intro d hd hu
    obtain ⟨hk,hkn,ha,hb⟩ := cross d hd hu
    have hfit : Fits (t d) (2*t d+d) := by
      by_contra hx
      have hl := above_next_square (by omega : 0 < m) hk ha hx
      rw [show 2*(t d+1)+d = 2*t d+d+2 by omega] at hb
      exact (not_le_of_gt hb) hl
    exact ⟨hk,hkn,hfit,quotas_of_fit hfit⟩
  · intro d e hd hde hu
    obtain ⟨hk,_,_,hb⟩ := cross d hd (by omega)
    obtain ⟨hp,_,ha,_⟩ := cross e (by omega) hu
    have hmem : t d+1 ∈ S e :=
      ⟨by omega,hb.trans_le (Nat.pow_le_pow_left (by omega) 2)⟩
    have hle : t e ≤ t d := by
      have := Nat.sInf_le hmem
      dsimp only [t] at this ⊢
      omega
    by_contra! hge
    rw [show t e = t d by omega] at ha
    obtain ⟨u,_,hu'⟩ := seq_square_at_square (by omega : 0 < m)
      (show 0 < t d+1 by omega)
    change u^2 = v (t d+1) at hu'
    rw [← hu'] at hb
    have hlo : 2*t d+e < u := by
      by_contra! hh
      have hh' : v (t d+1) ≤ v (t d) :=
        hu'.symm.le.trans ((Nat.pow_le_pow_left hh 2).trans ha)
      have hi : (t d)^2-1 < (t d+1)^2-1 := by
        have : 0 < (t d)^2 := pow_pos hk _
        rw [show (t d+1)^2 = (t d)^2+2*t d+1 by ring]; omega
      exact (not_le_of_gt (seq_strictMono (m^2) hi)) hh'
    exact (not_le_of_gt hb) (Nat.pow_le_pow_left (by omega) 2)

end OMA.S_oeis_a159629
