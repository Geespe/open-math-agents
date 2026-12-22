import OMAStatements.S_oeis_a159629

/-!
# OEIS A159629. Chains of scaled matches and the longest equal suffix

Partial results only. The main conjecture is not proved or refuted here.
See Copies.chain_discrepancy, Copies.chains_required, Copies.attain_maximum,
Copies.sharp_threshold and Copies.line_iff_sparse.
The first sections reuse the workspace files A159629.lean and A159629Contacts.lean.
The three-square theorem is the credited proof below. We use the upstream main
declaration only inside type_of%.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/proofs/oeis-a003679.R2.H1.lean#L37-L278 (via LTS Wiki)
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


-- OEIS A159629. Foundational lemmas through seq_seed_square_lower
-- by @anywheredoor, Left to Solve notes 863398-863400.
-- Uses note #863398
-- Uses note #863399
-- Uses note #863400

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

end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629

theorem seven_large {n : ℕ} (hn : n % 8 = 7) : 3 < c n := by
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

theorem small {n : ℕ} (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) : c n ≤ 3 := by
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


end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629

open Finset

lemma pullback_order (f : ℕ → ℕ) (hf : StrictMono f) {a b x y : ℕ}
    (ha : f a = 4*x) (hb : f b = 4*y) (hxy : x < y) :
    a < b ∧ b-a ≤ 4*(y-x) := by
  have h : a < b := hf.lt_iff_lt.mp (by omega)
  have H : ∀ n, a ≤ n → f a + (n-a) ≤ f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have := hf (show n < n+1 by omega)
      omega
  have := H b h.le
  omega

lemma pullback_label {x s : ℕ} (hs : c (4*x) = c s) : c x = c s :=
  (c_four_mul x).symm.trans hs

/-- Two periods of agreement force the offset to be a multiple of the period. -/
theorem aligned_run (r x d : ℕ)
    (h : ∀ j < 2*4^r, c (x+j) = c (x+j+d)) : 4^r ∣ d := by
  induction r generalizing x d with
  | zero => simp
  | succ r ih =>
    rw [pow_succ'] at h ⊢
    have hp : 0 < 4^r := by positivity
    have hd := offset_mod_four (x := x) (d := d) (fun j hj => h j (by omega))
    have hh : ∀ j < 2*4^r, c ((x+3)/4+j) = c ((x+3)/4+j+d/4) := by
      intro j hj
      rw [← c_four_mul ((x+3)/4+j), ← c_four_mul ((x+3)/4+j+d/4)]
      let i := 4*((x+3)/4+j)-x
      convert h i (by dsimp [i]; omega) using 2 <;> dsimp [i] <;> omega
    obtain ⟨v,hv⟩ := ih _ _ hh
    exact ⟨v, by rw [mul_assoc, ← hv]; omega⟩

namespace Copies

variable {f : ℕ → ℕ} {a t : ℕ}

structure Band (f : ℕ → ℕ) (a t : ℕ) : Prop where
  inc : StrictMono f
  label : ∀ x ∈ Ico a t, c (f x) = c x
  ahead : ∀ x ∈ Ico a t, 4*x < f x
  cap : ∀ x ∈ Ico a t, f x < 4*t

def off (f : ℕ → ℕ) (x : ℕ) := f x - x

def runs (f : ℕ → ℕ) (a t : ℕ) := (Ico a t).image (off f)

theorem off_mono (hf : StrictMono f) : Monotone (off f) := by
  apply monotone_nat_of_le_succ
  intro x
  have := hf (show x < x+1 by omega)
  unfold off
  omega

theorem off_eq (hf : StrictMono f) (x : ℕ) : f x = x + off f x := by
  have hx : x ≤ f x := hf.id_le x
  unfold off
  omega

lemma short (B : Band f a t) {x y r : ℕ}
    (hx : x ∈ Ico a t) (hy : y ∈ Ico a t)
    (he : off f x = off f y) (hd : ¬4^r ∣ off f x) :
    y < x + 2*4^r := by
  by_contra! hs
  apply hd
  apply aligned_run r x
  intro j hj
  have h : x+j ≤ y := by omega
  have hu : x+j ∈ Ico a t := mem_Ico.mpr ⟨(mem_Ico.mp hx).1.trans (by omega),
    lt_of_le_of_lt h (mem_Ico.mp hy).2⟩
  have hl := off_mono B.inc (show x ≤ x+j by omega)
  have hr := off_mono B.inc h
  have hc := (B.label _ hu).symm
  rw [off_eq B.inc (x+j), show off f (x+j) = off f x by omega] at hc
  exact hc

def miss (b : Bool) (P Q : Prop) : Prop := if b then P ∧ ¬Q else Q ∧ ¬P

def side (f : ℕ → ℕ) (b : Bool) (x : ℕ) : ℕ := if b then x else f x

lemma miss_properties (hf : StrictMono f) {x q : ℕ} {b : Bool}
    (hm : miss b (q ∣ x) (q ∣ f x)) :
    q ∣ side f b x ∧ ¬ q ∣ off f x := by
  have he := off_eq hf x
  cases b <;> simp [miss,side] at hm ⊢
  · refine ⟨hm.1, fun hd => hm.2 ?_⟩
    have hh := Nat.dvd_sub hm.1 hd
    rwa [show f x - off f x = x by omega] at hh
  · exact ⟨hm.1, fun hd => hm.2 (he.symm ▸ dvd_add hm.1 hd : q ∣ f x)⟩

def key (f : ℕ → ℕ) (b : Bool) (q x : ℕ) := (off f x, (side f b x / q) % 2)

lemma key_order (B : Band f a t) {x y r : ℕ} {b : Bool}
    (hx : x ∈ Ico a t) (hy : y ∈ Ico a t)
    (mx : miss b (4^r ∣ x) (4^r ∣ f x))
    (my : miss b (4^r ∣ y) (4^r ∣ f y))
    (he : key f b (4^r) x = key f b (4^r) y) : y ≤ x := by
  obtain ⟨hxq,hd⟩ := miss_properties B.inc mx
  have hyq := (miss_properties B.inc my).1
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  have hk := short B hx hy he₁ hd
  have hp : 0 < 4^r := by positivity
  obtain ⟨u,hu⟩ := hxq
  obtain ⟨v,hv⟩ := hyq
  change (side f b x / 4^r)%2 = (side f b y / 4^r)%2 at he₂
  rw [hu,hv,Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp] at he₂
  have hvu : v ≤ u := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_left (4^r) (show u+2 ≤ v by omega)
    rw [mul_add, mul_comm (4^r) 2] at hmul
    have hx' := off_eq B.inc x
    have hy' := off_eq B.inc y
    cases b <;> simp [side] at hu hv <;> omega
  have hmul := Nat.mul_le_mul_left (4^r) hvu
  have hx' := off_eq B.inc x
  have hy' := off_eq B.inc y
  cases b <;> simp [side] at hu hv <;> omega

open scoped Classical in
noncomputable def errors (f : ℕ → ℕ) (a t r : ℕ) (b : Bool) :=
  (Ico a t).filter fun x => miss b (4^r ∣ x) (4^r ∣ f x)

theorem errors_le (B : Band f a t) (r : ℕ) (b : Bool) :
    (errors f a t r b).card ≤ 2 * (runs f a t).card := by
  classical
  have ht : ((runs f a t) ×ˢ range 2).card = 2 * (runs f a t).card := by
    rw [card_product, card_range, mul_comm]
  rw [← ht]
  apply card_le_card_of_injOn (key f b (4^r))
  · intro x hx
    have hx' := (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_image_of_mem _ hx', mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  · intro x hx y hy h
    obtain ⟨hx,mx⟩ := mem_filter.mp hx
    obtain ⟨hy,my⟩ := mem_filter.mp hy
    exact le_antisymm (key_order B hy hx my mx h.symm) (key_order B hx hy mx my h)

end Copies
end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629.Copies
open Finset
open scoped Classical

variable {f : ℕ → ℕ} {a t : ℕ}

/-- Each edge goes from x to f(x)/4 and is allowed only for an exact division. -/
def chain (f : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | r+1, x => 4 ∣ f x ∧ chain f r (f x / 4)

noncomputable def exceptions (f : ℕ → ℕ) (a t r : ℕ) (b : Bool) :=
  (Ico a t).filter fun x => miss b (4^r ∣ x) (chain f r x)

theorem edge (B : Band f a t) {x : ℕ} (hx : x ∈ Ico a t) (h : 4 ∣ f x) :
    f x / 4 ∈ Ico a t ∧ x < f x / 4 ∧ c (f x / 4) = c x := by
  have hl := B.ahead _ hx
  have hu := B.cap _ hx
  have ha := (mem_Ico.mp hx).1
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,pullback_label ?_⟩
  rw [Nat.mul_div_cancel' h, B.label _ hx]

theorem chain_room (B : Band f a t) {x r : ℕ} (hx : x ∈ Ico a t)
    (h : chain f r x) : x + r < t := by
  induction r generalizing x with
  | zero => simpa using (mem_Ico.mp hx).2
  | succ r ih =>
    rw [chain] at h
    obtain ⟨hy,hl,_⟩ := edge B hx h.1
    have := ih hy h.2
    omega

lemma scale_dvd (r z : ℕ) : 4^(r+1) ∣ z ↔ 4 ∣ z ∧ 4^r ∣ z/4 := by
  rw [pow_succ']
  constructor
  · rintro ⟨v,rfl⟩
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨hz,v,hv⟩
    exact ⟨v,by rw [mul_assoc,← hv,Nat.mul_div_cancel' hz]⟩

lemma next_exception (B : Band f a t) {x r : ℕ} {b : Bool}
    (hx : x ∈ exceptions f a t (r+1) b) (he : x ∉ errors f a t (r+1) b) :
    4 ∣ f x ∧ f x / 4 ∈ exceptions f a t r b := by
  obtain ⟨hi,hm⟩ := mem_filter.mp hx
  have hn : ¬miss b (4^(r+1) ∣ x) (4^(r+1) ∣ f x) :=
    fun h => he (mem_filter.mpr ⟨hi,h⟩)
  rw [chain] at hm
  rw [scale_dvd r (f x)] at hn
  have hh : 4 ∣ f x ∧ miss b (4^r ∣ f x / 4) (chain f r (f x / 4)) := by
    cases b <;> simp only [miss, Bool.false_eq_true, if_false, if_true] at * <;> tauto
  exact ⟨hh.1,mem_filter.mpr ⟨(edge B hi hh.1).1,hh.2⟩⟩

theorem chain_discrepancy (B : Band f a t) (r : ℕ) (b : Bool) :
    (exceptions f a t r b).card ≤ 2*r*(runs f a t).card := by
  induction r with
  | zero =>
    cases b <;> simp [exceptions,miss,chain]
  | succ r ih =>
    let X := exceptions f a t (r+1) b
    let E := errors f a t (r+1) b
    have hl : (X \ E).card ≤ (exceptions f a t r b).card := by
      apply card_le_card_of_injOn (fun s => f s / 4)
      · intro x hx
        exact (next_exception B (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2
      · intro x hx y hy he
        have dx := (next_exception B (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
        have dy := (next_exception B (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2).1
        change f x / 4 = f y / 4 at he
        exact B.inc.injective (by omega)
    have hE : E.card ≤ 2*(runs f a t).card := errors_le B _ _
    have hu : X.card ≤ (X \ E).card + E.card :=
      (card_le_card (show X ⊆ (X \ E) ∪ E from fun i hi => by
        by_cases h : i ∈ E
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (card_union_le _ _)
    change X.card ≤ _
    rw [Nat.mul_succ,add_mul]
    omega

noncomputable def starts (f : ℕ → ℕ) (a t r : ℕ) :=
  (Ico a t).filter fun x => chain f r x

noncomputable def multiples (a t r : ℕ) :=
  (Ico a t).filter fun x => 4^r ∣ x

theorem chain_count (B : Band f a t) (r : ℕ) :
    (multiples a t r).card ≤ (starts f a t r).card + 2*r*(runs f a t).card ∧
    (starts f a t r).card ≤ (multiples a t r).card + 2*r*(runs f a t).card := by
  have h₁ : multiples a t r ⊆ starts f a t r ∪ exceptions f a t r true := by
    intro x hx
    obtain ⟨hi,hd⟩ := mem_filter.mp hx
    by_cases h : chain f r x
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by simpa [miss] using And.intro hd h⟩)
  have h₂ : starts f a t r ⊆ multiples a t r ∪ exceptions f a t r false := by
    intro x hx
    obtain ⟨hi,hc⟩ := mem_filter.mp hx
    by_cases h : 4^r ∣ x
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by simpa [miss] using And.intro hc h⟩)
  exact ⟨(card_le_card h₁).trans ((card_union_le _ _).trans
           (Nat.add_le_add_left (chain_discrepancy B _ _) _)),
         (card_le_card h₂).trans ((card_union_le _ _).trans
           (Nat.add_le_add_left (chain_discrepancy B _ _) _))⟩

end OMA.S_oeis_a159629.Copies

namespace OMA.S_oeis_a159629
open Finset

namespace Copies

private theorem two_of_small {n : ℕ} (hn : c n ≤ 2) : ∃ x y : ℕ, n = x^2+y^2 := by
  have rep := @Nat.sInf_mem {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}
    (by
      obtain ⟨a,b,u,v,hv⟩ := Nat.sum_four_squares n
      exact ⟨4, ![a,b,u,v], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hv⟩)
  change ∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n at rep
  generalize c n = k at hn rep
  obtain ⟨f,hf⟩ := rep
  interval_cases k
  · exact ⟨0,0,by simpa using hf.symm⟩
  · exact ⟨f 0,0,by simpa [Fin.sum_univ_succ] using hf.symm⟩
  · exact ⟨f 0,f 1,by simpa [Fin.sum_univ_succ] using hf.symm⟩

/-- A factor 3 modulo 4, coprime to its cofactor, obstructs two squares. -/
lemma obstruction {i b : ℕ} (hi : 0 < i) (hb : b % 4 = 3) (hd : i ∣ b+1) :
    2 < c (i*b) := by
  by_contra! h
  have hmul := Nat.eq_sq_add_sq_iff.mp (two_of_small h)
  have hn : b ≠ 0 := by omega
  have hn' : i*b ≠ 0 := mul_ne_zero hi.ne' hn
  have hu : ∃ x y : ℕ, b = x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hr
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpb := Nat.dvd_of_mem_primeFactors hp
    have hpi : ¬ p ∣ i := by
      intro he
      have hone : p ∣ 1 := by
        have := Nat.dvd_sub (he.trans hd) hpb
        simpa using this
      exact hpr.not_dvd_one hone
    have hmem : p ∈ (i*b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_of_dvd_right hpb _,hn'⟩
    have : Fact p.Prime := ⟨hpr⟩
    have hh := hmul p hmem hr
    rwa [padicValNat.mul hi.ne' hn,padicValNat.eq_zero_of_not_dvd hpi,zero_add] at hh
  obtain ⟨u,v,hv⟩ := hu
  have sq (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
    have h4 : ∀ a : Fin 4, a.val^2%4 = 0 ∨ a.val^2%4 = 1 := by decide
    rw [Nat.pow_mod]
    exact h4 ⟨x%4,by omega⟩
  have := sq u
  have := sq v
  omega

theorem before_multiple {i t : ℕ} (hi : 0 < i) (ht : 0 < t)
    (hd : 8*i^2 ∣ t) : 2 < c (t-i) := by
  obtain ⟨v,rfl⟩ := hd
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hp : 0 < i*v := by positivity
  have he : 8*i^2*v-i = i*(8*(i*v)-1) := by rw [Nat.mul_sub, mul_one, show 8*i^2*v = i*(8*(i*v)) by ring]
  rw [he]
  apply obstruction hi (by omega)
  exact ⟨8*v, by rw [Nat.sub_add_cancel (by omega : 1 ≤ 8*(i*v))]; ring⟩

theorem same_tail_label (i : ℕ) (hi : 0 < i) {t : ℕ} (ht : 0 < t)
    (hd : 8*i^2 ∣ t) : c (4*t-i) = c (t-i) := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases he : 4 ∣ i
    · obtain ⟨j,rfl⟩ := he
      obtain ⟨v,rfl⟩ := hd
      let u := 8*j^2*(4*v)
      have eq : 8*(4*j)^2*v = 4*u := by unfold u; ring
      rw [eq] at ht ⊢
      rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, c_four_mul, c_four_mul]
      exact ih j (by omega) (by omega) (by omega) ⟨4*v,rfl⟩
    · have h₁ := before_multiple hi ht hd
      have h₂ := before_multiple hi (show 0 < 4*t by omega) (dvd_mul_of_dvd_right hd 4)
      have hm : 8 ∣ t := dvd_trans (dvd_mul_right _ _) hd
      have hl : i ≤ t := by
        have := Nat.le_of_dvd ht hd
        nlinarith
      by_cases h7 : (t-i)%8 = 7
      · have h₃ := seven_large h7
        have h₄ := seven_large (n := 4*t-i) (by omega)
        have := c_le_four (t-i)
        have := c_le_four (4*t-i)
        omega
      · have h₃ := small (n := t-i) (by omega) h7
        have h₄ := small (n := 4*t-i) (by omega) (by omega)
        omega

/-- A whole suffix of an actual square block can agree with the target suffix. -/
theorem common_suffix {H N : ℕ} (hN : 0 < N) (hm : 4*H.factorial ∣ N)
    {i : ℕ} (hi : i ≤ H) : c ((2*N)^2-i) = c (N^2-i) := by
  rw [show (2*N)^2 = 4*N^2 by ring]
  by_cases hz : i = 0
  · simpa [hz] using c_four_mul (N^2)
  have hu : 4*i ∣ N := (Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial (by omega) hi)).trans hm
  apply same_tail_label i (by omega) (by positivity)
  obtain ⟨v,rfl⟩ := hu
  exact ⟨2*v^2, by ring⟩

/-- Positive inputs before t map to x+3t. At t the line 4x is reached exactly. -/
theorem local_contact (H L : ℕ) : ∃ N > L, H < N ∧
    Band (fun x => x+3*N^2) (N^2-H) (N^2) ∧
    (∀ x ∈ Icc (N^2-H) (N^2), c (x+3*N^2) = c x) ∧
    N^2+3*N^2 = 4*N^2 := by
  let N := 4*H.factorial*(H+L+1)
  have hp := Nat.factorial_pos H
  have hl : H+L+1 ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hc (x : ℕ) (hx : x ∈ Icc (N^2-H) (N^2)) : c (x+3*N^2) = c x := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    have := common_suffix (N := N) (H := H) (by omega) ⟨H+L+1,rfl⟩
      (i := N^2-x) (by omega)
    rw [show (2*N)^2 = 4*N^2 by ring,
        show 4*N^2-(N^2-x) = x+3*N^2 by omega, Nat.sub_sub_self h2] at this
    exact this
  refine ⟨N,by omega,by omega,⟨?_,?_,?_,?_⟩,hc,by omega⟩
  · intro x y h
    dsimp
    omega
  · intro x hx
    exact hc x (mem_Icc.mpr ⟨(mem_Ico.mp hx).1,(mem_Ico.mp hx).2.le⟩)
  · intro x hx
    have := (mem_Ico.mp hx).2
    omega
  · intro x hx
    have := (mem_Ico.mp hx).2
    omega

end Copies
end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629.Copies
open Finset

/-- One-based version of the walk, with a zero inserted for convenience. -/
noncomputable def walk (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => seq (m^2) n

theorem walk_at (m : ℕ) {x : ℕ} (hx : 0 < x) : walk m x = seq (m^2) (x-1) := by
  cases x with
  | zero => omega
  | succ x => rfl

theorem walk_inc {m : ℕ} (hm : 0 < m) : StrictMono (walk m) := by
  apply strictMono_nat_of_lt_succ
  intro x
  cases x with
  | zero => change 0 < m^2; positivity
  | succ x => exact (seq_next_mem _ _).1

theorem walk_label {m : ℕ} (hm : 0 < m) (x : ℕ) : c (walk m x) = c x := by
  cases x with
  | zero => rfl
  | succ x => exact seq_color_of_square_seed hm _

theorem walk_step {m x y : ℕ} (hx : 0 < x) (hle : walk m x < y)
    (hc : c y = c (x+1)) : walk m (x+1) ≤ y := by
  cases x with
  | zero => omega
  | succ x => exact seq_next_min hle hc

theorem contact_band {m t : ℕ} (hm : 0 < m)
    (prior : ∀ i, 0 < i → i < t → 4*i < walk m i)
    (hit : walk m t ≤ 4*t) {a : ℕ} (ha : 0 < a) : Band (walk m) a t := by
  refine ⟨walk_inc hm,fun x _ => walk_label hm x,?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    exact prior x (by omega) hu
  · intro x hx
    exact (walk_inc hm (mem_Ico.mp hx).2).trans_le hit

theorem chains_required (hmain : type_of% @OMA.S_oeis_a159629.main)
    {m : ℕ} (hm : 2 < m) : ∃ t > 1, walk m t ≤ 4*t ∧
    ∀ a > 0, Band (walk m) a t ∧ ∀ r b,
      (exceptions (walk m) a t r b).card ≤ 2*r*(runs (walk m) a t).card := by
  obtain ⟨N,hN⟩ := hmain m hm
  have hx : ∃ t : ℕ, 0 < t ∧ walk m t ≤ 4*t := by
    refine ⟨N+1,by omega,?_⟩
    rw [walk_at m (by omega), hN _ (by omega), Nat.add_sub_cancel]
    exact seq_base_upper _
  let t := Nat.find hx
  obtain ⟨ht,hh⟩ := Nat.find_spec hx
  have ht' : 1 < t := by
    change 0 < t at ht
    change walk m t ≤ 4*t at hh
    by_contra! h
    rw [show t = 1 by omega] at hh
    change m^2 ≤ 4*1 at hh
    nlinarith
  refine ⟨t,ht',hh,?_⟩
  intro a ha
  have hb : Band (walk m) a t := by
    apply contact_band (by omega) _ hh ha
    intro i hi hj
    by_contra! h
    exact (Nat.find_min hx hj) ⟨hi,h⟩
  exact ⟨hb,chain_discrepancy hb⟩

theorem suffix_threshold {m H N x : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hd : 4*H.factorial ∣ N) (hx : 0 < x) (hl : N^2-H ≤ x) (hu : x ≤ N^2) :
    walk m (N^2) ≤ 4*N^2 ↔ walk m x ≤ x+3*N^2 := by
  constructor
  · intro he
    have hh := off_mono (walk_inc hm) hu
    unfold off at hh
    omega
  · intro he
    have step (y : ℕ) (hy : x ≤ y) (hz : y ≤ N^2) : walk m y ≤ y+3*N^2 := by
      induction y, hy using Nat.le_induction with
      | base => exact he
      | succ y hy ih =>
        have hprev := ih (by omega)
        apply walk_step (by omega) (by omega)
        have hh := common_suffix hN hd (i := N^2-(y+1)) (by omega)
        rw [show (2*N)^2 = 4*N^2 by ring,
            show 4*N^2-(N^2-(y+1)) = y+1+3*N^2 by omega, Nat.sub_sub_self hz] at hh
        exact hh
    have := step _ hu le_rfl
    omega

theorem line_iff_sparse {m : ℕ} (hm : 0 < m) :
    (∀ i > 0, 4*i < walk m i) ↔
    ∀ L : ℕ, ∃ H N : ℕ, L < H ∧ H < N ∧ 4*H.factorial ∣ N ∧
      4*N^2-H < walk m (N^2-H) := by
  constructor
  · intro h L
    let H := L+1
    let N := 4*H.factorial*(H+1)
    have hH := Nat.factorial_pos H
    have hn : H+1 ≤ N := Nat.le_mul_of_pos_left _ (by omega)
    have hp : H < N^2 := hn.trans (Nat.le_self_pow (by decide) N)
    have hd : 4*H.factorial ∣ N := ⟨H+1,rfl⟩
    have hbound := (suffix_threshold hm (by omega) hd (x := N^2-H)
      (by omega) le_rfl (by omega)).not.mp (not_le.mpr (h (N^2) (by omega)))
    exact ⟨H,N,by unfold H; omega,hn,hd,by omega⟩
  · intro h i hi
    obtain ⟨H,N,hH,hN,hd,he⟩ := h i
    have hp : H < N^2 := lt_of_lt_of_le hN (Nat.le_self_pow (by decide) N)
    by_contra! hle
    rw [walk_at m hi] at hle
    have hlow := seq_linear_barrier (s := m^2) (k := i-1) (by
      rw [Nat.sub_add_cancel hi]
      exact hle) (j := N^2-H-1) (by
        have : 2*N ≤ N^2 := by nlinarith
        omega)
    rw [walk_at m (by omega : 0 < N^2-H)] at he
    omega

end OMA.S_oeis_a159629.Copies

namespace OMA.S_oeis_a159629.Copies
open Finset

/-- At a fixed positive 2-adic valuation of N this is the first
    distance where agreement is impossible for every odd part. -/
theorem forced_mismatch (q u : ℕ) (hu : u%2 = 1) :
    c ((2*(2^(q+1)*u))^2-4^q) ≠ c ((2^(q+1)*u)^2-4^q) := by
  have e₁ : (2*(2^(q+1)*u))^2-4^q = 4^q*(16*u^2-1) := by
    rw [Nat.mul_sub,mul_one,pow_succ]
    rw [show 4^q = (2^q)^2 by rw [← pow_mul,mul_comm q 2,pow_mul]; rfl]
    congr 1
    ring
  have e₂ : (2^(q+1)*u)^2-4^q = 4^q*(4*u^2-1) := by
    rw [Nat.mul_sub,mul_one,pow_succ]
    rw [show 4^q = (2^q)^2 by rw [← pow_mul,mul_comm q 2,pow_mul]; rfl]
    congr 1
    ring
  have ho : u^2%2 = 1 := by rw [Nat.pow_mod, hu]
  rw [e₁,e₂,c_four_pow_mul,c_four_pow_mul]
  have h₁ := seven_large (n := 16*u^2-1) (by omega)
  have h₂ := small (n := 4*u^2-1) (by omega) (by omega)
  omega

theorem odd_mismatch {N : ℕ} (ho : N%2 = 1) (hn : 1 < N) :
    c ((2*N)^2-2) ≠ c (N^2-2) := by
  have h8 : N^2%8 = 1 := by
    have hh : ∀ x : Fin 8, x.val%2 = 1 → x.val^2%8 = 1 := by decide
    rw [Nat.pow_mod]
    exact hh ⟨N%8,by omega⟩ (by change N%8%2 = 1; omega)
  have hp : 2 < N^2 := by nlinarith
  rw [show (2*N)^2 = 4*N^2 by ring]
  have h₁ := seven_large (n := N^2-2) (by omega)
  have h₂ := small (n := 4*N^2-2) (by omega) (by omega)
  omega

private lemma unscaled {i N : ℕ} (hi : 0 < i) (h4 : ¬ 4 ∣ i)
    (hn : 0 < N) (hm : 4 ∣ N) (hd : 2*i ∣ N) :
    c ((2*N)^2-i) = c (N^2-i) := by
  have gt (z : ℕ) (hz : 0 < z) (h : 2*i ∣ z) : 2 < c (z^2-i) := by
    obtain ⟨v,rfl⟩ := h
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hz)
    have hp : 0 < i*v^2 := by positivity
    have he : (2*i*v)^2-i = i*(4*(i*v^2)-1) := by
      rw [Nat.mul_sub, mul_one,show (2*i*v)^2 = i*(4*(i*v^2)) by ring]
    rw [he]
    apply obstruction hi (by omega)
    exact ⟨4*v^2,by rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*(i*v^2))]; ring⟩
  have h₁ := gt N hn hd
  have h₂ := gt (2*N) (by omega) (dvd_mul_of_dvd_right hd 2)
  have hh : 8 ∣ N^2 := by
    obtain ⟨v,hv⟩ := hm
    exact ⟨2*v^2,by rw [hv]; ring⟩
  have hl := Nat.le_of_dvd hn hd
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) N
  rw [show (2*N)^2 = 4*N^2 by ring] at h₂ ⊢
  by_cases h7 : (N^2-i)%8 = 7
  · have := seven_large h7
    have := seven_large (n := 4*N^2-i) (by omega)
    have := c_le_four (N^2-i)
    have := c_le_four (4*N^2-i)
    omega
  · have := small (n := N^2-i) (by omega) h7
    have := small (n := 4*N^2-i) (by omega) (by omega)
    omega

theorem maximal_suffix (q u : ℕ) (hu : 0 < u)
    (hm : ∀ j < 4^q, j%2 = 1 → j ∣ u) {i : ℕ} (hi : i < 4^q) :
    c ((2*(2^(q+1)*u))^2-i) = c ((2^(q+1)*u)^2-i) := by
  induction q generalizing i with
  | zero =>
    have : i = 0 := by norm_num at hi; omega
    rw [this,Nat.sub_zero,Nat.sub_zero,show (2*(2^(0+1)*u))^2 = 4*(2^(0+1)*u)^2 by ring,
        c_four_mul]
  | succ q ih =>
    rw [pow_succ' 4] at hi hm
    by_cases h4 : 4 ∣ i
    · obtain ⟨j,rfl⟩ := h4
      have he := ih (fun s hs => hm s (by omega)) (i := j) (by omega)
      let V := 2^(q+1)*u
      have ha : 2^(q+1+1)*u = 2*V := by unfold V; rw [pow_succ',mul_assoc]
      have strip (w : ℕ) : c ((2*w)^2-4*j) = c (w^2-j) := by
        rw [show (2*w)^2 = 4*w^2 by ring, ← Nat.mul_sub_left_distrib, c_four_mul]
      rw [ha,strip (2*V),strip V]
      exact he
    · have hdiv : 4 ∣ 2^(q+1+1) := ⟨2^q, by rw [pow_succ,pow_succ]; ring⟩
      apply unscaled (by omega) h4 (by positivity) (dvd_mul_of_dvd_left hdiv u)
      by_cases hodd : i%2 = 1
      · exact Nat.mul_dvd_mul (dvd_trans (by decide : 2 ∣ 4) hdiv) (hm i hi hodd)
      · rw [show 2*i = 4*(i/2) by omega]
        exact Nat.mul_dvd_mul hdiv (hm _ (by omega) (by omega))

theorem attain_maximum (q L : ℕ) : ∃ u > L, u%2 = 1 ∧
    (∀ i < 4^q, c ((2*(2^(q+1)*u))^2-i) = c ((2^(q+1)*u)^2-i)) ∧
    c ((2*(2^(q+1)*u))^2-4^q) ≠ c ((2^(q+1)*u)^2-4^q) := by
  let S := (range (4^q)).filter fun j => j%2 = 1
  let P := ∏ j ∈ S, j
  have oddP : P%2 = 1 := by
    have h : ∀ A : Finset ℕ, (∀ j ∈ A, j%2 = 1) → (∏ j ∈ A, j)%2 = 1 := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert x A hx ih =>
        intro h
        rw [prod_insert hx, Nat.mul_mod, h x (mem_insert_self _ _),
          ih (fun j hj => h j (mem_insert_of_mem hj))]
    exact h S (fun j hj => (mem_filter.mp hj).2)
  let u := (2*L+1)*P
  have ho : u%2 = 1 := by unfold u; rw [Nat.mul_mod,oddP]; omega
  have hl : L < u := lt_of_lt_of_le (show L < 2*L+1 by omega)
    (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨u,hl,ho,?_,forced_mismatch q u ho⟩
  intro i hi
  apply maximal_suffix q u (by omega) _ hi
  intro j hj hodd
  have hj' : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj,hodd⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun n : ℕ => n) hj') _

/-- If the last Q-1 interior labels agree and the label at distance Q
    differs, the threshold test at distance Q is strict. -/
theorem cancel_suffix {m t Q : ℕ} (hm : 0 < m) (hq : 0 < Q) (ht : Q < t)
    (he : ∀ i < Q, c (4*t-i) = c (t-i)) (hne : c (4*t-Q) ≠ c (t-Q)) :
    walk m t ≤ 4*t ↔ walk m (t-Q) < 4*t-Q := by
  constructor
  · intro h
    have hmono := off_mono (walk_inc hm) (show t-Q ≤ t by omega)
    unfold off at hmono
    have hn : walk m (t-Q) ≠ 4*t-Q := by
      intro hh
      exact hne ((congrArg c hh).symm.trans (walk_label hm _))
    omega
  · intro h
    have hl (x : ℕ) (hx : t-Q ≤ x) (hu : x ≤ t) : walk m x ≤ x+3*t := by
      induction x, hx using Nat.le_induction with
      | base => omega
      | succ y hy ih =>
        have hprev := ih (by omega)
        apply walk_step (by omega) (by omega)
        have hh := he (t-(y+1)) (by omega)
        rw [show 4*t-(t-(y+1)) = y+1+3*t by omega,Nat.sub_sub_self hu] at hh
        exact hh
    have := hl t (by omega) le_rfl
    omega

theorem sharp_threshold {m q u : ℕ} (hm : 0 < m) (ho : u%2 = 1)
    (hd : ∀ j < 4^q, j%2 = 1 → j ∣ u) :
    let N := 2^(q+1)*u
    walk m (N^2) ≤ 4*N^2 ↔ walk m (N^2-4^q) < 4*N^2-4^q := by
  let N := 2^(q+1)*u
  have hp : 0 < u := by omega
  have hs : 4^q < N^2 := by
    have he : N^2 = 4^q*(4*u^2) := by
      unfold N
      rw [pow_succ,show 4^q = (2^q)^2 by rw [← pow_mul,mul_comm q 2,pow_mul]; rfl]
      ring
    rw [he]
    exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)
  apply cancel_suffix hm (by positivity) hs
  · intro i hi
    rw [show 4*N^2 = (2*N)^2 by ring]
    exact maximal_suffix q u hp hd hi
  · rw [show 4*N^2 = (2*N)^2 by ring]
    exact forced_mismatch q u ho

end OMA.S_oeis_a159629.Copies
