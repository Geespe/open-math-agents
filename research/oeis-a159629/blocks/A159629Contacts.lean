import OMAStatements.S_oeis_a159629

/-!
# Adjacent mergers and first contacts for OEIS A159629

Partial results. Theorems many_pairs and large_merger give adjacent seeds in every
tail that agree eventually. Theorem first_contact locates a necessary event
for any merger with the base. The full conjecture remains open.

The preliminary lemmas are from the workspace files A159629GapCounts.lean
and A159629Reverse.lean, with their source credits retained.
-/

-- OEIS A159629. Foundational lemmas through seq_seed_square_lower
-- by @anywheredoor, Left to Solve notes 863398-863400.
-- Uses note #863398
-- Uses note #863399
-- Uses note #863400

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

/-- Output square root for seed root m at one-based index k². -/
noncomputable def rootAt (m k : ℕ) : ℕ := (seq (m^2) (k^2-1)).sqrt

theorem root_sq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (rootAt m k)^2 = seq (m^2) (k^2-1) := by
  obtain ⟨u, _, hu⟩ := seq_square_at_square hm hk
  unfold rootAt
  rw [← hu]
  simp [pow_two]

/-- An increasing match up to and including the next square, from
    above a² to at most b². Only a finite interval is tested. -/
def Reach (k a b : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, a^2 ≤ f (k^2-1) ∧ f ((k+1)^2-1) ≤ b^2 ∧
    ∀ i, k^2-1 ≤ i → i < (k+1)^2-1 →
      f i < f (i+1) ∧ c (f (i+1)) = c (i+2)

theorem reach_weaken {k a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b')
    (h : Reach k a b) : Reach k a' b' := by
  obtain ⟨f, h₁, h₂, hf⟩ := h
  exact ⟨f, (Nat.pow_le_pow_left ha 2).trans h₁,
    h₂.trans (Nat.pow_le_pow_left hb 2), hf⟩

theorem reach_walk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Reach k (rootAt m k) (rootAt m (k+1)) :=
  ⟨seq (m^2), (root_sq hm hk).le, (root_sq hm (by omega)).ge,
    fun i _ _ => seq_next_mem _ i⟩

theorem unsquare {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h'
  have hx : b^2 < a^2 := by gcongr
  omega

theorem reach_from_walk {m k b : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Reach k (rootAt m k) b ↔ rootAt m (k+1) ≤ b := by
  constructor
  · rintro ⟨f, h₁, h₂, hf⟩
    rw [root_sq hm hk] at h₁
    have hh : ∀ i, k^2-1 ≤ i → i ≤ (k+1)^2-1 → seq (m^2) i ≤ f i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => h₁
      | succ i hi ih =>
        intro hle
        obtain ⟨hi', hc⟩ := hf i hi (by omega)
        exact seq_next_min ((ih (by omega)).trans_lt hi') hc
    apply unsquare
    rw [root_sq hm (by omega : 0 < k+1)]
    have hle := Nat.pow_le_pow_left (by omega : k ≤ k+1) 2
    exact (hh _ (by omega) le_rfl).trans h₂
  · intro h
    exact reach_weaken le_rfl h (reach_walk hm hk)

noncomputable def stepRoot (k a : ℕ) : ℕ := sInf {b | Reach k a b}

theorem reach_iff {k a b : ℕ} (hk : 0 < k) :
    Reach k a b ↔ stepRoot k a ≤ b := by
  constructor
  · exact fun h => @Nat.sInf_le {b | Reach k a b} b h
  · intro h
    have hr : a ≤ rootAt (a+1) k := by
      apply unsquare
      rw [root_sq (by omega : 0 < a+1) hk]
      exact (Nat.pow_le_pow_left (by omega : a ≤ a+1+k-1) 2).trans
        (seq_seed_square_lower (a+1) k (by omega) hk)
    have he : ∃ b, Reach k a b :=
      ⟨_, reach_weaken hr le_rfl (reach_walk (by omega : 0 < a+1) hk)⟩
    exact reach_weaken le_rfl h (@Nat.sInf_mem {b | Reach k a b} he)

theorem step_walk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    stepRoot k (rootAt m k) = rootAt m (k+1) :=
  le_antisymm ((reach_iff hk).mp (reach_walk hm hk))
    ((reach_from_walk hm hk).mp ((reach_iff hk).mpr le_rfl))

theorem step_mono {k : ℕ} (hk : 0 < k) : Monotone (stepRoot k) := by
  intro a b hab
  exact (reach_iff hk).mp (reach_weaken hab le_rfl ((reach_iff hk).mpr le_rfl))

theorem root_lower (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    m+k-1 ≤ rootAt m k := by
  apply unsquare
  rw [root_sq hm hk]
  exact seq_seed_square_lower m k hm hk

theorem reach_strict {k a b : ℕ} (hk : 0 < k) (h : Reach k a b) : a < b := by
  obtain ⟨f,ha,hb,hf⟩ := h
  have hp : 0 < k^2 := by positivity
  have hq : (k+1)^2 = k^2 + 2*k+1 := by ring
  have ht : k^2-1 < (k+1)^2-1 := by omega
  have hi (i : ℕ) (h₀ : k^2-1 < i) (h₁ : i ≤ (k+1)^2-1) : f (k^2-1) < f i := by
    induction i, h₀ using Nat.le_induction with
    | base => exact (hf _ le_rfl (by omega)).1
    | succ i hi ih => exact (ih (by omega)).trans (hf i (by omega) (by omega)).1
  have hlt := ha.trans_lt ((hi _ ht le_rfl).trans_le hb)
  exact lt_of_not_ge fun hba => (not_le_of_gt hlt) (Nat.pow_le_pow_left hba 2)

theorem step_strict {k : ℕ} (hk : 0 < k) (r : ℕ) : r < stepRoot k r :=
  reach_strict hk ((reach_iff hk).mpr le_rfl)

theorem three_label {n : ℕ} (h : n % 8 = 3) : c n = 3 := by
  have hu := small (n := n) (by omega) (by omega)
  have bad (x y : ℕ) : x^2+y^2 ≠ n := by
    intro he
    have sq (a : ℕ) : a^2%4 = 0 ∨ a^2%4 = 1 := by
      have chk : ∀ a : Fin 4, a.val^2%4 = 0 ∨ a.val^2%4 = 1 := by decide
      rw [Nat.pow_mod]
      exact chk ⟨a%4,by omega⟩
    have := sq x
    have := sq y
    omega
  by_contra hn
  have rep := @Nat.sInf_mem {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}
    (by
      obtain ⟨a,b,u,v,hv⟩ := Nat.sum_four_squares n
      exact ⟨4, ![a,b,u,v], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hv⟩)
  change ∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n at rep
  have hl : c n ≤ 2 := by omega
  generalize c n = k at hl rep
  obtain ⟨f,hf⟩ := rep
  interval_cases k
  · simp at hf
    omega
  · exact bad (f 0) 0 (by simpa [Fin.sum_univ_succ] using hf)
  · exact bad (f 0) (f 1) (by simpa [Fin.sum_univ_succ] using hf)

theorem interior_label {k i : ℕ} (hi : 0 < i) (hu : i ≤ 2*k) : 2 ≤ c (k^2+i) := by
  have hn : c (k^2+i) ≠ 0 := fun h => by
    have := (c_eq_zero_iff _).mp h
    omega
  by_contra! h
  obtain ⟨x,_,he⟩ := (c_eq_one_iff (k^2+i)).mp (by omega)
  rcases le_or_gt x k with h'|h'
  · have := Nat.pow_le_pow_left h' 2
    omega
  · have := Nat.pow_le_pow_left (show k+1 ≤ x by omega) 2
    nlinarith

/-- Eight consecutive positions at each of the indicated sums of squares
    offer all three labels that occur in the interior of an input block. -/
theorem eight_choices {r x z : ℕ} (hx : 0 < x) (hr : x^2 ≤ 2*r)
    (hl : 2 ≤ z) (hu : z ≤ 4) :
    ∃ y, r^2+x^2 ≤ y ∧ y ≤ r^2+x^2+7 ∧ c y = z := by
  let t := r^2+x^2
  have exists_res (a : ℕ) (ha : a < 8) : ∃ y, t ≤ y ∧ y ≤ t+7 ∧ y%8 = a :=
    ⟨t + (a+8-t%8)%8, by omega, by omega, by omega⟩
  interval_cases z
  · have hm := interior_label (k := r) (i := x^2) (by positivity) hr
    have h₂ : c (r^2+x^2) ≤ 2 :=
      @Nat.sInf_le {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = r^2+x^2} 2
        ⟨![r,x], by simp [Fin.sum_univ_succ]⟩
    exact ⟨r^2+x^2,le_rfl,by omega,le_antisymm h₂ hm⟩
  · obtain ⟨y,hy,hy',he⟩ := exists_res 3 (by decide)
    exact ⟨y,hy,hy',three_label he⟩
  · obtain ⟨y,hy,hy',he⟩ := exists_res 7 (by decide)
    exact ⟨y,hy,hy',le_antisymm (c_le_four y) (seven_large he)⟩

def farRoot (k : ℕ) : ℕ := 2*k^2+6*k+8

theorem far_reach {k r : ℕ} (hk : 0 < k) (h : farRoot k ≤ r) : Reach k r (r+1) := by
  have bound (j : ℕ) (hj : j ≤ 2*k) : (j+3)^2 + 7 ≤ 2*r := by
    have := Nat.pow_le_pow_left (show j+3 ≤ 2*k+3 by omega) 2
    unfold farRoot at h
    nlinarith
  have aux (j : ℕ) : ∃ y, 0 < j → j ≤ 2*k →
      r^2+(j+3)^2 ≤ y ∧ y ≤ r^2+(j+3)^2+7 ∧ c y = c (k^2+j) := by
    by_cases hj : 0 < j ∧ j ≤ 2*k
    · obtain ⟨y,hy⟩ := eight_choices (r := r) (x := j+3) (by omega)
        (by have := bound j hj.2; omega) (interior_label hj.1 hj.2) (c_le_four _)
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨0,fun h₁ h₂ => (hj ⟨h₁,h₂⟩).elim⟩
  choose y hy using aux
  let a := k^2-1
  let b := (k+1)^2-1
  have hp : 0 < k^2 := by positivity
  have ha : a+1 = k^2 := by dsimp [a]; omega
  have hb : b+1 = (k+1)^2 := by
    dsimp [b]
    have : 0 < (k+1)^2 := by positivity
    omega
  have hab : b = a+2*k+1 := by rw [show (k+1)^2 = k^2+2*k+1 by ring] at hb; omega
  let f := fun i => if i = a then r^2 else if i = b then (r+1)^2 else y (i-a)
  have inside (i : ℕ) (hi : a < i) (hi' : i < b) :
      r^2+(i-a+3)^2 ≤ f i ∧ f i ≤ r^2+(i-a+3)^2+7 ∧ c (f i) = c (i+1) := by
    have hh := hy (i-a) (by omega) (by omega)
    rw [show k^2+(i-a) = i+1 by omega] at hh
    simpa [f,ne_of_gt hi,ne_of_lt hi'] using hh
  have fa : f a = r^2 := by simp [f]
  have fb : f b = (r+1)^2 := by simp [f,show b ≠ a by omega]
  refine ⟨f,fa.ge,fb.le,?_⟩
  intro i hi hi'
  change a ≤ i at hi
  change i < b at hi'
  by_cases he : i+1 = b
  · obtain ⟨_,hu,_⟩ := inside i (by omega) hi'
    have hn := bound (i-a) (by omega)
    rw [he,fb,show i+2 = (k+1)^2 by omega]
    exact ⟨by nlinarith, ((c_eq_one_iff _).mpr ⟨r+1,by omega,rfl⟩).trans
      ((c_eq_one_iff _).mpr ⟨k+1,by omega,rfl⟩).symm⟩
  · obtain ⟨hl,_,hc⟩ := inside (i+1) (by omega) (by omega)
    refine ⟨?_,hc⟩
    rcases hi.eq_or_lt with hia|hia
    · rw [show f i = r^2 from (congrArg f hia.symm).trans fa]
      have : 0 < (i+1-a+3)^2 := by positivity
      omega
    · obtain ⟨_,hu,_⟩ := inside i hia hi'
      rw [show i+1-a+3 = (i-a)+4 by omega] at hl
      nlinarith [show 0 < i-a by omega]

theorem far_step {k r : ℕ} (hk : 0 < k) (h : farRoot k ≤ r) :
    stepRoot k r = r+1 :=
  le_antisymm ((reach_iff hk).mp (far_reach hk h)) (step_strict hk r)

theorem root_initial {m j : ℕ} (hm : 0 < m) (hf : farRoot j ≤ m) :
    rootAt m (j+1) = m+j := by
  induction j with
  | zero => simp [rootAt,seq,pow_two]
  | succ j ih =>
    have h₁ : farRoot j ≤ m := by unfold farRoot at *; nlinarith
    rw [← step_walk hm (by omega : 0 < j+1),ih h₁,far_step (by omega) (by omega)]
    omega

/-! Adjacent pairs that meet in every tail. -/

/-- Count the adjacent seed pairs with indices j,j+1, m ≤ j < B,
that have already merged by input k². -/
noncomputable def pairs (k m B : ℕ) : ℕ :=
  ((Finset.Ico m B).filter (fun j => rootAt j k = rootAt (j+1) k)).card

theorem seed_order {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) :
    rootAt a k ≤ rootAt b k := by
  apply unsquare
  rw [root_sq ha hk,root_sq (by omega) hk]
  exact seq_seed_mono _ (Nat.pow_le_pow_left hab 2)

theorem edge_count {k m B : ℕ} (hk : 0 < k) (hm : 0 < m) (hb : m ≤ B) :
    rootAt m k + B ≤ rootAt B k + m + pairs k m B := by
  induction B, hb using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    have he : Finset.Ico m (b+1) = insert b (Finset.Ico m b) := by
      ext j
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    have hx := seed_order hk (show 0 < b by omega) (show b ≤ b+1 by omega)
    unfold pairs at ih ⊢
    rw [he,Finset.filter_insert]
    split
    · rename_i h
      rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

theorem pairs_lower {k m B : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (hb : m ≤ B)
    (hB : farRoot (k-1) ≤ B) :
    rootAt 2 k + 1 ≤ k + m + pairs k m B := by
  have he := edge_count hk (by omega : 0 < m) hb
  have hh := root_initial (by omega : 0 < B) hB
  rw [Nat.sub_add_cancel hk] at hh
  have := seed_order hk (by decide : 0 < 2) hm
  omega

theorem root_drift {k q : ℕ} (hk : 0 < k) (hq : k^2 < 4^q) :
    k ≤ (18*q+6)*(rootAt 2 k-k) := by
  have h := growth (m := 2) (by decide) hq
  rw [← root_sq (by decide : 0 < 2) hk] at h
  have hl := root_lower 2 k (by decide) hk
  have hu := seq_base_upper (k^2-1)
  rw [Nat.sub_add_cancel (pow_pos hk _)] at hu
  have hc : rootAt 2 k ≤ 2*k := by
    apply unsquare
    rw [root_sq (by decide : 0 < 2) hk]
    exact hu.trans (by nlinarith)
  have hf : (rootAt 2 k)^2-k^2 = (rootAt 2 k-k)*(rootAt 2 k+k) := by
    have hdiff : rootAt 2 k-k+k = rootAt 2 k := by omega
    exact Nat.sub_eq_of_eq_add (by nlinarith [congrArg (fun a : ℕ => a^2) hdiff])
  rw [hf] at h
  have hh := Nat.mul_le_mul_left (6*q+2) (Nat.mul_le_mul_left (rootAt 2 k-k)
    (show rootAt 2 k+k ≤ 3*k by omega))
  apply Nat.le_of_mul_le_mul_left _ hk
  nlinarith only [h,hh]

def checkRoot (m : ℕ) := 448*m*(Nat.log 4 m+1)

theorem root_drift_at {m : ℕ} (hm : 2 ≤ m) :
    checkRoot m + 2*m ≤ rootAt 2 (checkRoot m) := by
  let L := Nat.log 4 m
  let k := checkRoot m
  have hk : 0 < k := by unfold k checkRoot; positivity
  have h₁ : m < 4^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : L+1 ≤ 4^L := Nat.lt_pow_self (by decide)
  have h₃ : k < 4^(2*L+6) := by
    have h₄ : 448*m < 4^5*4^(L+1) := by
      exact Nat.mul_lt_mul_of_lt_of_lt (by decide) h₁
    have he : 4^5*4^(L+1)*4^L = 4^(2*L+6) := by rw [← pow_add,← pow_add]; congr 1; omega
    rw [← he]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (448*m) h₂)
      (Nat.mul_lt_mul_of_pos_right h₄ (by positivity))
  have hq := Nat.pow_lt_pow_left h₃ (by decide : 2 ≠ 0)
  rw [← pow_mul] at hq
  have hw := root_drift hk hq
  have hl : (18*((2*L+6)*2)+6)*(2*m) ≤ k := by
    change _ ≤ 448*m*(L+1)
    nlinarith
  have hh := Nat.le_of_mul_le_mul_left (hl.trans hw) (by omega)
  change k + 2*m ≤ rootAt 2 k
  omega

/-- In every tail there are many distinct adjacent pairs which agree
forever. A pair may merge with a walk other than the base walk. -/
theorem many_pairs {m : ℕ} (hm : 2 ≤ m) :
    m+1 ≤ pairs (checkRoot m) m (farRoot (checkRoot m-1)) := by
  have hk : 0 < checkRoot m := by unfold checkRoot; positivity
  have hb : m ≤ farRoot (checkRoot m-1) := by
    have hl : m ≤ checkRoot m := by unfold checkRoot; nlinarith
    unfold farRoot
    omega
  have := pairs_lower hk hm hb le_rfl
  have := root_drift_at hm
  omega

theorem large_merger {m : ℕ} (hm : 2 ≤ m) :
    ∃ j, m ≤ j ∧ j < farRoot (checkRoot m-1) ∧
      ∀ n ≥ (checkRoot m)^2, seq (j^2) (n-1) = seq ((j+1)^2) (n-1) := by
  have hk : 0 < checkRoot m := by unfold checkRoot; positivity
  have hh := many_pairs hm
  unfold pairs at hh
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hh)
  obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hmem
  refine ⟨j,hl,hu,fun n hn => seq_eq_of_eq_later (k := (checkRoot m)^2-1) ?_ (by omega)⟩
  rw [← root_sq (by omega : 0 < j) hk,← root_sq (by omega : 0 < j+1) hk,he]

/-- Arbitrarily late mergers. No assertion about meeting the base is made. -/
theorem late_mergers (T : ℕ) :
    ∃ j > T, (∀ n ≤ T, seq (j^2) (n-1) ≠ seq ((j+1)^2) (n-1)) ∧
      ∃ N : ℕ, ∀ n > N, seq (j^2) (n-1) = seq ((j+1)^2) (n-1) := by
  have ht : T+2 ≤ farRoot T := by unfold farRoot; omega
  obtain ⟨j,hj,_,h⟩ := large_merger (show 2 ≤ farRoot T by omega)
  refine ⟨j,by omega,?_,(checkRoot (farRoot T))^2,fun n hn => h n hn.le⟩
  intro n hn he
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) (T+1)
  have hl := seq_eq_of_eq_later he (show n-1 ≤ (T+1)^2-1 by omega)
  have hh : rootAt j (T+1) = rootAt (j+1) (T+1) := congrArg Nat.sqrt hl
  rw [root_initial (by omega) hj, root_initial (by omega) (show farRoot T ≤ j+1 by omega)] at hh
  omega

/-- A negative answer would also produce arbitrarily late mergers
strictly above the base at every input. -/
theorem above_base_iff :
    ¬ (type_of% @OMA.S_oeis_a159629.main) ↔
    ∀ T : ℕ, ∃ j > T, (∀ n : ℕ, seq 4 (n-1) < seq (j^2) (n-1)) ∧
      (∀ n ≤ T, seq (j^2) (n-1) ≠ seq ((j+1)^2) (n-1)) ∧
      ∃ N : ℕ, ∀ n > N, seq (j^2) (n-1) = seq ((j+1)^2) (n-1) := by
  constructor
  · intro h T
    change ¬ (∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n > N,
      seq (m^2) (n-1) = seq 4 (n-1)) at h
    push Not at h
    obtain ⟨m,hm,h⟩ := h
    obtain ⟨j,hj,h₁,h₂⟩ := late_mergers (m+T)
    refine ⟨j,by omega,?_,fun n hn => h₁ n (by omega),h₂⟩
    intro n
    have hlow : seq 4 (n-1) ≤ seq (m^2) (n-1) :=
      seq_seed_mono _ (show 2^2 ≤ m^2 from Nat.pow_le_pow_left hm.le _)
    have hhi : seq (m^2) (n-1) ≤ seq (j^2) (n-1) :=
      seq_seed_mono _ (Nat.pow_le_pow_left (by omega) 2)
    refine lt_of_lt_of_le (lt_of_le_of_ne hlow ?_) hhi
    intro he
    obtain ⟨u,hu,hne⟩ := h n
    exact hne (seq_eq_of_eq_later he.symm (by omega))
  · intro h hc
    obtain ⟨j,hj,h₁,_⟩ := h 2
    obtain ⟨N,hN⟩ := hc j hj
    exact (ne_of_gt (h₁ (N+1))) (hN _ (by omega))

/-! Tests for constant offsets using inert primes. -/

def Norm2 (n : ℕ) : Prop := ∃ a b : ℕ, n = a^2 + b^2

theorem norm2_iff (n : ℕ) : Norm2 n ↔ c n ≤ 2 := by
  constructor
  · rintro ⟨u,v,rfl⟩
    exact @Nat.sInf_le {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = u^2+v^2} 2
      ⟨![u,v], by simp [Fin.sum_univ_succ]⟩
  · intro hl
    have rep := @Nat.sInf_mem {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}
      (by
        obtain ⟨a,b,u,v,hv⟩ := Nat.sum_four_squares n
        exact ⟨4, ![a,b,u,v], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hv⟩)
    change ∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n at rep
    generalize c n = k at hl rep
    obtain ⟨f,hf⟩ := rep
    interval_cases k
    · exact ⟨0,0,by simpa using hf.symm⟩
    · exact ⟨f 0,0,by simpa [Fin.sum_univ_succ] using hf.symm⟩
    · exact ⟨f 0,f 1,by simpa [Fin.sum_univ_succ] using hf.symm⟩

theorem inert_coords {p u v : ℕ} (hp : p.Prime) (hr : p%4 = 3)
    (hd : p ∣ u^2 + v^2) : p ∣ u ∧ p ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  have hv : (v : ZMod p) = 0 := by
    by_contra he
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' he (eq_neg_of_add_eq_zero_left h) hr
  rw [hv] at h
  simp at h
  exact ⟨(ZMod.natCast_eq_zero_iff _ p).mp h,(ZMod.natCast_eq_zero_iff _ p).mp hv⟩

theorem inert_descent {p n : ℕ} (hp : p.Prime) (hr : p%4 = 3)
    (hn : Norm2 n) (hd : p ∣ n) : ∃ z, n = p^2*z ∧ Norm2 z := by
  obtain ⟨a,b,rfl⟩ := hn
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert_coords hp hr hd
  exact ⟨u^2+v^2,by ring,u,v,rfl⟩

theorem descaling {p n : ℕ} (hp : p.Prime) (hr : p%4 = 3) (e : ℕ)
    (hn : Norm2 ((p^e)^2*n)) : Norm2 n := by
  induction e with
  | zero => simpa using hn
  | succ e ih =>
    rw [pow_succ' p e,mul_pow,mul_assoc] at hn
    obtain ⟨t,ht,ht'⟩ := inert_descent hp hr hn
      (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _)
    rw [← Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ht] at ht'
    exact ih ht'

/-- If two lifts of a modular solution have translated norms, the second
coordinate vanishes modulo p. Then a nonzero residue of the shift can be
excluded by choosing the order of the coordinates. -/
theorem second_coord {p u v D : ℕ} (hp : p.Prime) (hr : p%4 = 3)
    (hd : p ∣ u^2+v^2+D) (hn : Norm2 (u^2+v^2+D))
    (hn' : Norm2 (u^2+(v+p)^2+D)) : p ∣ v := by
  have eq : u^2+(v+p)^2+D = (u^2+v^2+D)+p*(2*v+p) := by ring
  obtain ⟨s,hs,_⟩ := inert_descent hp hr hn hd
  obtain ⟨t,ht,_⟩ := inert_descent hp hr hn'
    (by rw [eq]; exact dvd_add hd (dvd_mul_right _ _))
  have hv : p^2 ∣ p*(2*v+p) := by
    apply (Nat.dvd_add_iff_right (show p^2 ∣ u^2+v^2+D from ⟨s,hs⟩)).mpr
    exact ⟨t,eq.symm.trans ht⟩
  rw [sq] at hv
  have hd' := Nat.dvd_of_mul_dvd_mul_left hp.pos hv
  have h' := (Nat.dvd_add_iff_left (dvd_refl p)).mpr hd'
  exact (hp.dvd_mul.mp h').resolve_left (fun h => by have := Nat.le_of_dvd (by decide) h; omega)

theorem residues_for_shift {p : ℕ} (hp : p.Prime) (D : ℕ) :
    ∃ a b : ℕ, p ∣ a^2+b^2+D ∧ (p ∣ b → p ∣ a) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,h⟩ := ZMod.sq_add_sq p (-(D : ZMod p))
  have hd : p ∣ u.val^2+v.val^2+D := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h,neg_add_cancel]
  by_cases hv : p ∣ v.val
  · exact ⟨v.val,u.val,by rwa [add_comm (v.val^2)],fun _ => hv⟩
  · exact ⟨u.val,v.val,hd,fun hy => (hv hy).elim⟩

/-- Pick a prescribed residue just above a given scaled threshold. -/
theorem just_after {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a t : ℕ) :
    ∃ u, u ≡ a [MOD p] ∧ t < q*u ∧ q*u ≤ t+q*p := by
  let j := t/q
  let w := (a + p - (j+1)%p)%p
  have hm := Nat.mod_lt (j+1) hp
  have hw : w < p := Nat.mod_lt _ hp
  refine ⟨j+1+w,?_,?_,?_⟩
  · have he := (Nat.mod_modEq (j+1) p).symm.add (Nat.mod_modEq (a+p-(j+1)%p) p)
    rw [show (j+1)%p + (a+p-(j+1)%p) = a+p by omega] at he
    exact he.trans (by simp [Nat.ModEq])
  · exact lt_of_lt_of_le (show t < q*(j+1) from (Nat.div_lt_iff_lt_mul hq).mp
      (by dsimp [j]; omega) |>.trans_eq (mul_comm _ _))
      (Nat.mul_le_mul_left _ (by omega))
  · have hi : q*j ≤ t := Nat.mul_div_le _ _
    exact (Nat.mul_le_mul_left q (show j+1+w ≤ j+p by omega)).trans
      (by rw [mul_add]; omega)

def width (k R : ℕ) := 4*R*(Nat.sqrt (2*(k+1)*R)+R)

/-- Both trial norms lie in a short interval, uniformly in the residues. -/
theorem trial_points {p q k R x : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : q*p ≤ R) (hr : R ≤ k) (hx : k^2 ≤ x) (hx' : x < (k+1)^2)
    (a b : ℕ) : ∃ u v, u ≡ a [MOD p] ∧ v ≡ b [MOD p] ∧
      x ≤ q^2*(u^2+v^2) ∧ q^2*(u^2+(v+p)^2) ≤ x+width k R := by
  obtain ⟨u,hu,hl,hh⟩ := just_after hp hq a (k-R)
  have hlow : k+1 ≤ q*u+R := by omega
  have hup : q*u ≤ k := by omega
  have hs : (q*u)^2 ≤ x := (Nat.pow_le_pow_left hup 2).trans hx
  let w := x-(q*u)^2
  have he : x = (q*u)^2+w := by dsimp [w]; omega
  have hw : w ≤ 2*(k+1)*R := by
    have hid := Nat.mul_le_mul_right (k+1+q*u) hlow
    nlinarith [Nat.mul_le_mul_left R (show k+1+q*u ≤ 2*(k+1) by omega)]
  obtain ⟨v,hv,hv₀,hv₁⟩ := just_after hp hq b w.sqrt
  refine ⟨u,v,hu,hv,?_,?_⟩
  · have ht := Nat.sqrt_lt.mp hv₀
    nlinarith
  · have h₁ : q*(v+p) ≤ w.sqrt + 2*R := by rw [mul_add]; omega
    have h₂ := Nat.pow_le_pow_left h₁ 2
    have h₃ := Nat.sqrt_le w
    have h₄ := Nat.mul_le_mul_left (4*R) (Nat.sqrt_le_sqrt hw)
    unfold width
    nlinarith only [he,h₂,h₃,h₄]

/-- A long translated run preserves membership in the set of sums of two
squares. Lifting a residue pair then forces two more factors of p. -/
theorem force_step {k x R d p e : ℕ} (hr : R ≤ k)
    (hx : k^2 ≤ x) (hx' : x < (k+1)^2)
    (h : ∀ j ≤ width k R, c (x+j) = c (x+j+d))
    (hp : p.Prime) (hp' : p%4 = 3) (hs : p^e*p ≤ R)
    (hd : (p^e)^2 ∣ d) : (p^(e+1))^2 ∣ d := by
  obtain ⟨D,rfl⟩ := hd
  obtain ⟨a,b,hab,hb⟩ := residues_for_shift hp D
  obtain ⟨u,v,hu,hv,hl,ht⟩ := trial_points hp.pos (pow_pos hp.pos _) hs hr hx hx' a b
  have preserve (w : ℕ) (h₁ : v ≤ w) (h₂ : w ≤ v+p) : Norm2 (u^2+w^2+D) := by
    let y := (p^e)^2*(u^2+w^2)
    have hlow : x ≤ y := hl.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.pow_le_pow_left h₁ 2) _))
    have hhigh : y ≤ x + width k R :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left h₂ 2) _)).trans ht
    have hc := h (y-x) (by omega)
    rw [Nat.add_sub_of_le hlow] at hc
    have hy : Norm2 y := ⟨p^e*u,p^e*w,by dsimp [y]; ring⟩
    apply descaling hp hp' e
    rw [mul_add]
    exact (norm2_iff _).mpr (hc ▸ (norm2_iff _).mp hy)
  have hd' := (((hu.pow 2).add (hv.pow 2)).add_right D).dvd_iff (dvd_refl p)
  have hd₁ := hd'.mpr hab
  have hn := preserve v le_rfl (by omega)
  have hdv := second_coord hp hp' hd₁ hn (preserve (v+p) (by omega) le_rfl)
  have hdu := (hu.dvd_iff (dvd_refl p)).mpr (hb ((hv.dvd_iff (dvd_refl p)).mp hdv))
  obtain ⟨z,hz,_⟩ := inert_descent hp hp' hn hd₁
  have hs₁ : p^2 ∣ u^2+v^2 := dvd_add (pow_dvd_pow_of_dvd hdu _) (pow_dvd_pow_of_dvd hdv _)
  have hD := (Nat.dvd_add_iff_right hs₁).mpr (show p^2 ∣ u^2+v^2+D from ⟨z,hz⟩)
  rw [pow_succ p e,mul_pow]
  exact mul_dvd_mul_left _ hD

theorem force_power {k x R d p : ℕ} (hr : R ≤ k)
    (hx : k^2 ≤ x) (hx' : x < (k+1)^2)
    (h : ∀ j ≤ width k R, c (x+j) = c (x+j+d))
    (hp : p.Prime) (hp' : p%4 = 3) (e : ℕ) (he : p^e ≤ R) :
    (p^e)^2 ∣ d := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ] at he
    exact force_step hr hx hx' h hp hp' he (ih ((Nat.le_mul_of_pos_right _ hp.pos).trans he))

/-- A product certificate for an arbitrary list of pairwise coprime prime powers. -/
theorem force_list {k x R d : ℕ} (hr : R ≤ k)
    (hx : k^2 ≤ x) (hx' : x < (k+1)^2)
    (h : ∀ j ≤ width k R, c (x+j) = c (x+j+d))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p%4=3) (hR : 0 < R) :
    (∏ p ∈ s, p^(Nat.log p R))^2 ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have h' (a : ℕ) (ha : a ∈ s) := hs a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hn,mul_pow]
    have hc : p.Coprime (∏ a ∈ s, a^Nat.log a R) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact ((Nat.coprime_primes hp.1 (h' a ha).1).mpr (fun he => hn (he ▸ ha))).pow_right _
    exact ((hc.pow_left _).pow _ _).mul_dvd_of_dvd_of_dvd
      (force_power hr hx hx' h hp.1 hp.2 _ (Nat.pow_log_le_self p hR.ne')) (ih h')

/-- Four inert primes suffice for a sublinear bound on each translated run. -/
theorem no_long_run {k x R d : ℕ} (hr : R ≤ k) (hR : 0 < R)
    (hx : k^2 ≤ x) (hx' : x < (k+1)^2) (hd : 0 < d)
    (hsize : d*4389^2 ≤ R^8)
    (h : ∀ j ≤ width k R, c (x+j) = c (x+j+d)) : False := by
  have H := force_list hr hx hx' h {3,7,11,19} (by decide) hR
  have L := Nat.le_of_dvd hd H
  simp at L
  have bound (p : ℕ) (hp : 1 < p) : R < p^(Nat.log p R)*p := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hp _
  have h₁ := Nat.mul_lt_mul_of_lt_of_lt (bound 3 (by decide)) (bound 7 (by decide))
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt (bound 11 (by decide)) (bound 19 (by decide))
  have h₃ := Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  have h₄ := Nat.pow_lt_pow_left h₃ (by decide : 2 ≠ 0)
  have h₅ := Nat.mul_le_mul_right (4389^2) L
  nlinarith only [h₄,h₅,hsize]

/-! The displacement required for a first contact with the line 4n. -/

/-- Keep the original estimate for ordinary offsets. Charge each multiple
of 4^q twice that power, using the bound from the inert primes. -/
def cost (q n : ℕ) := capacity q n + 2 * (4^q * (n / 4^q))

theorem cost_mono (q : ℕ) : Monotone (cost q) := by
  intro a b hab
  exact Nat.add_le_add (capacity_mono _ hab) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.div_le_div_right hab)))

theorem cost_next (q n : ℕ) : cost (q+1) n = cost q n + 6*(4^q*(n/4^q)) := by
  have recur (r x : ℕ) : cost (r+1) x = 8*(x-x/4) + 4*cost r (x/4) := by
    unfold cost
    rw [capacity,Nat.div_div_eq_div_mul,pow_succ' 4 r]
    ring
  induction q generalizing n with
  | zero =>
    rw [recur]
    simp only [cost,capacity,pow_zero,Nat.div_one]
    omega
  | succ q ih =>
    rw [recur,recur q n,ih,Nat.div_div_eq_div_mul,pow_succ' 4 q]
    ring

theorem cost_range (q a b : ℕ) :
    cost q b + (6*q+2)*a ≤ cost q a + (6*q+2)*b + 2*(4^q-1) := by
  induction q with
  | zero => simp [cost,capacity,add_comm]
  | succ q ih =>
    have ha := Nat.mod_add_div a (4^q)
    have hm := Nat.mod_lt a (show 0 < 4^q by positivity)
    have hb := Nat.mul_div_le b (4^q)
    have hp : 0 < 4^q := by positivity
    rw [cost_next,cost_next,pow_succ 4 q]
    rw [show 6*(q+1)+2 = (6*q+2)+6 by omega,add_mul (6*q+2) 6 a,add_mul (6*q+2) 6 b]
    omega

theorem cost_run {k R x d q l : ℕ} (hr : R ≤ k) (hR : 0 < R)
    (hx : k^2 ≤ x) (hx' : x < (k+1)^2) (hd : 0 < d)
    (hsize : d*4389^2 ≤ R^8) (hq : width k R ≤ 2*4^q)
    (h : ∀ j < l, c (x+j) = c (x+j+d)) :
    l + cost q (d-1) ≤ cost q d := by
  by_cases hm : 4^q ∣ d
  · have hw : l ≤ width k R := by
      by_contra! h'
      exact no_long_run hr hR hx hx' hd hsize (fun j hj => h j (by omega))
    have h₁ := Nat.mul_div_le (d-1) (4^q)
    have h₂ := Nat.mul_div_cancel' hm
    have h₃ : (d-1)/4^q < d/4^q := by
      by_contra! hn
      have := Nat.mul_le_mul_left (4^q) hn
      omega
    have h₄ := Nat.mul_le_mul_left (4^q) (show (d-1)/4^q + 1 ≤ d/4^q from h₃)
    rw [mul_add,mul_one] at h₄
    have := capacity_mono q (show d-1 ≤ d by omega)
    unfold cost
    omega
  · have := constant_run hm h
    have hi := Nat.mul_le_mul_left (4^q) (show (d-1)/4^q ≤ d/4^q from
      Nat.div_le_div_right (by omega))
    unfold cost
    omega

/-- Uniform over the location of the offset interval, even when the
interval contains multiples of every small power of four. -/
theorem local_budget {k R q a b x l : ℕ} {D : ℕ → ℕ}
    (hr : R ≤ k) (hR : 0 < R) (hx : k^2 ≤ x) (hx' : x+l ≤ (k+1)^2)
    (hsize : b*4389^2 ≤ R^8) (hq : width k R ≤ 2*4^q)
    (hab : a ≤ b) (mono : Monotone D)
    (h : ∀ j < l, a < D j ∧ D j ≤ b ∧ c (x+j) = c (x+j+D j)) :
    l + cost q a ≤ cost q b := by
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
    have hp := ih (l := t) (by omega) (by nlinarith) (by
      intro j hj
      obtain ⟨hl,_,hc⟩ := h j (by omega)
      exact ⟨hl, le_of_not_gt (fun hh => Nat.not_le_of_lt hj
        (@Nat.sInf_le S j (Or.inr hh))),hc⟩)
    by_cases he : l ≤ t
    · have := cost_mono q (show b ≤ b+1 by omega)
      omega
    have eq (j : ℕ) (hj : j < l-t) : D (t+j) = b+1 := by
      have := mono (show t ≤ t+j by omega)
      have := (h (t+j) (by omega)).2.1
      omega
    have hh := cost_run (x := x+t) (l := l-t) hr hR (by omega) (by omega)
      (by omega) hsize hq (by
      intro j hj
      have hc := (h (t+j) (by omega)).2.2
      rwa [eq j hj, ← Nat.add_assoc] at hc)
    simp only [Nat.add_sub_cancel] at hh
    omega

theorem interval_budget {k R q a b x l : ℕ} {D : ℕ → ℕ}
    (hr : R ≤ k) (hR : 0 < R) (hx : k^2 ≤ x) (hx' : x+l ≤ (k+1)^2)
    (hsize : b*4389^2 ≤ R^8) (hq : width k R ≤ 2*4^q)
    (hab : a ≤ b) (mono : Monotone D)
    (h : ∀ j < l, a < D j ∧ D j ≤ b ∧ c (x+j) = c (x+j+D j)) :
    l ≤ (6*q+2)*(b-a) + 2*(4^q-1) := by
  have := local_budget hr hR hx hx' hsize hq hab mono h
  have := cost_range q a b
  rw [Nat.mul_sub]
  omega

/-- A necessary condition for reaching the line 4n after starting above
it at a square. The offset at the start is at least 3k²+4k+1. -/
theorem contact_budget {m k h : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hh : h ≤ 2*k+1) (ha : (2*k+1)^2 ≤ seq (m^2) (k^2-1))
    (hb : seq (m^2) (k^2-1+h) ≤ 4*(k^2+h)) :
    4*k+1 ≤ 3*h ∧ ∀ R q : ℕ, R ≤ k → 0 < R →
      3*(k^2+h)*4389^2 ≤ R^8 → width k R ≤ 2*4^q →
      h ≤ (6*q+2)*(3*h-4*k)+2*(4^q-1) := by
  let D (j : ℕ) := seq (m^2) (k^2-1+j) - (k^2+j)
  have hd : Monotone D := by
    apply monotone_nat_of_le_succ
    intro j
    have := (seq_next_mem (m^2) (k^2-1+j)).1
    rw [Nat.add_assoc (k^2-1) j 1] at this
    dsimp [D]
    omega
  have hp : 0 < k^2 := by positivity
  have hl : 3*k^2+4*k < D 0 := by
    dsimp [D]
    rw [show (2*k+1)^2 = 4*k^2+4*k+1 by ring] at ha
    omega
  have hu : D h ≤ 3*(k^2+h) := by dsimp [D]; omega
  have hh₀ := hd (Nat.zero_le h)
  refine ⟨by omega,?_⟩
  intro R q hr hr' hs hq
  have ht := interval_budget (x := k^2) (a := 3*k^2+4*k) (l := h) hr hr' le_rfl
    (by nlinarith) hs hq (by omega) hd (by
      intro j hj
      have h₁ := hl.trans_le (hd (Nat.zero_le j))
      refine ⟨h₁,(hd hj.le).trans hu,?_⟩
      have he : k^2+j+D j = seq (m^2) (k^2-1+j) := by dsimp [D] at h₁ ⊢; omega
      rw [he,seq_color_of_square_seed hm,show k^2-1+j+1 = k^2+j by omega])
  rwa [show 3*(k^2+h)-(3*k^2+4*k) = 3*h-4*k by omega] at ht

/-- The first contact, not just a later square, lies in a constrained
part of its block. At most two units of overshoot are possible. -/
theorem first_contact {m n : ℕ} (hm : 2 < m) (hn : 0 < n)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ k h : ℕ, m-2 ≤ k ∧ 0 < h ∧ h ≤ 2*k+1 ∧ k^2+h ≤ n ∧
      (∀ i : ℕ, 0 < i → i < k^2+h → 4*i < seq (m^2) (i-1)) ∧
      4*(k^2+h) ≤ seq (m^2) (k^2-1+h)+2 ∧
      seq (m^2) (k^2-1+h) ≤ 4*(k^2+h) ∧
      4*k+1 ≤ 3*h ∧ ∀ R q : ℕ, R ≤ k → 0 < R →
        3*(k^2+h)*4389^2 ≤ R^8 → width k R ≤ 2*4^q →
        h ≤ (6*q+2)*(3*h-4*k)+2*(4^q-1) := by
  let S := {t : ℕ | seq (m^2) t ≤ 4*(t+1)}
  let t := sInf S
  have hh : n-1 ∈ S := by
    change seq (m^2) (n-1) ≤ 4*(n-1+1)
    rw [he]
    exact seq_base_upper _
  have hb : seq (m^2) t ≤ 4*(t+1) := @Nat.sInf_mem S ⟨_,hh⟩
  have ht : t ≤ n-1 := @Nat.sInf_le S _ hh
  have prior (j : ℕ) (hj : j < t) : 4*(j+1) < seq (m^2) j := by
    by_contra! h
    exact (not_le_of_gt hj) (@Nat.sInf_le S j h)
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,seq] at hb
    nlinarith
  let k := t.sqrt
  let h := t+1-k^2
  have ha : k^2 ≤ t := by rw [sq]; exact Nat.sqrt_le t
  have hu : t < (k+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt t
  have hp : 0 < k := by by_contra! hh'; rw [show k=0 by omega] at hu; norm_num at hu; omega
  have hp' : 0 < k^2 := by positivity
  have hi : k^2+h = t+1 := by dsimp [h]; omega
  have ht' : k^2-1+h = t := by omega
  have hh' : h ≤ 2*k+1 := by nlinarith
  have hm' : 0 < m := by omega
  have hlim := seq_seed_square_lower m (k+1) hm' (by omega)
  have hnext := seq_linear_barrier hb (show t ≤ (k+1)^2-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (k+1)^2)] at hnext
  have hk : m-2 ≤ k := by
    by_contra! h
    have H := Nat.pow_le_pow_left (show 2*(k+1)+1 ≤ m+(k+1)-1 by omega) 2
    nlinarith
  have p := prior (k^2-1) (by omega)
  obtain ⟨r,_,hr⟩ := seq_square_at_square hm' hp
  have hr' : 2*k+1 ≤ r := by
    by_contra! hn'
    have := Nat.pow_le_pow_left (show r ≤ 2*k by omega) 2
    rw [Nat.sub_add_cancel hp'] at p
    nlinarith
  have hsq := (Nat.pow_le_pow_left hr' 2).trans hr.le
  have hcap : seq (m^2) (k^2-1+h) ≤ 4*(k^2+h) := by rwa [ht',hi]
  refine ⟨k,h,hk,by omega,hh',by omega,?_,?_,hcap,contact_budget hm' hp hh' hsq hcap⟩
  · intro i hi₀ hi'
    have := prior (i-1) (by omega)
    omega
  · have := prior (t-1) (by omega)
    have := seq_strictMono (m^2) (show t-1 < t by omega)
    rw [hi,ht']
    omega

/-- In the useful parameter range the correction is a positive fraction
of k divided by the number of levels in the test. -/
theorem late_contact_bound {m k h R q : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hh : h ≤ 2*k+1) (ha : (2*k+1)^2 ≤ seq (m^2) (k^2-1))
    (hb : seq (m^2) (k^2-1+h) ≤ 4*(k^2+h))
    (hr : R ≤ k) (hR : 0 < R) (hs : 3*(k+1)^2*4389^2 ≤ R^8)
    (hq : width k R ≤ 2*4^q) (he : 6*4^q ≤ k) :
    k ≤ (6*q+2)*(3*h-4*k) := by
  have hu : k^2+h ≤ (k+1)^2 := by nlinarith
  obtain ⟨hl,ht⟩ := contact_budget hm hk hh ha hb
  have := ht R q hr hR ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans hs) hq
  omega

/-- The finite test uses the lowest possible square strictly above 4k².
If that square cannot reach 4(k+1)², no higher one can do so. -/
theorem band_separation {m K L : ℕ} (hm : 0 < m) (hk : 0 < K) (hl : K ≤ L)
    (hstart : 4*K^2 < seq (m^2) (K^2-1))
    (hno : ∀ k, K ≤ k → k < L → ¬ Reach k (2*k+1) (2*(k+1)))
    {j n : ℕ} (hj : m ≤ j) (hn : 0 < n) (hu : n ≤ L^2) :
    4*n < seq (j^2) (n-1) := by
  have sep : 4*L^2 < seq (m^2) (L^2-1) := by
    clear hu
    induction L, hl using Nat.le_induction with
    | base => exact hstart
    | succ k hK ih =>
      have hp : 0 < k := by omega
      have hi := ih (fun t ht ht' => hno t ht (by omega))
      by_contra! h
      have hr : 2*k+1 ≤ rootAt m k := by
        by_contra! h'
        have hh := Nat.pow_le_pow_left (show rootAt m k ≤ 2*k by omega) 2
        rw [root_sq hm hp] at hh
        nlinarith
      have hr' : rootAt m (k+1) ≤ 2*(k+1) := by
        apply unsquare
        rw [root_sq hm (by omega)]
        nlinarith
      exact hno k hK (by omega) (reach_weaken hr hr' (reach_walk hm hp))
  by_contra! h
  have h₁ : seq (m^2) (n-1) ≤ 4*(n-1+1) :=
    (seq_seed_mono (n-1) (Nat.pow_le_pow_left hj 2)).trans (by rw [Nat.sub_add_cancel hn]; exact h)
  have h₂ := seq_linear_barrier h₁ (show n-1 ≤ L^2-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L^2)] at h₂
  omega

end OMA.S_oeis_a159629
