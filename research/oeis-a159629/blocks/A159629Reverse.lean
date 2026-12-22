import OMAStatements.S_oeis_a159629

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

theorem reach_scale {k a b : ℕ} (h : Reach k a b) (j : ℕ) :
    Reach k (2^j*a) (2^j*b) := by
  obtain ⟨f, ha, hb, hf⟩ := h
  have hsq (x : ℕ) : (2^j*x)^2 = 4^j*x^2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    rfl
  refine ⟨fun t => 4^j * f t, ?_, ?_, ?_⟩
  · rw [hsq]
    exact Nat.mul_le_mul_left _ ha
  · rw [hsq]
    exact Nat.mul_le_mul_left _ hb
  · intro i hi hj
    obtain ⟨hlt, hc⟩ := hf i hi hj
    exact ⟨Nat.mul_lt_mul_of_pos_left hlt (by positivity),
      (c_four_pow_mul _ _).trans hc⟩

theorem root_lower (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    m+k-1 ≤ rootAt m k := by
  apply unsquare
  rw [root_sq hm hk]
  exact seq_seed_square_lower m k hm hk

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


/-- Last admissible starting root. The set lists the predecessors of
    inadmissible positive roots, so the least element is the cutoff. -/
noncomputable def back (k s : ℕ) : ℕ := sInf {a | s < stepRoot k (a+1)}

theorem back_spec {k s : ℕ} (hk : 0 < k) : s < stepRoot k (back k s + 1) :=
  @Nat.sInf_mem {a | s < stepRoot k (a+1)}
    ⟨s, lt_trans (Nat.lt_succ_self s) (step_strict hk (s+1))⟩

theorem step_self {k : ℕ} (hk : 0 < k) : stepRoot k k = k+1 := by
  have hp : 0 < k^2 := by positivity
  have hq : 0 < (k+1)^2 := by positivity
  have h : Reach k k (k+1) :=
    ⟨fun i => i+1,by dsimp; omega,by dsimp; omega,fun i _ _ => ⟨by dsimp; omega,rfl⟩⟩
  exact le_antisymm ((reach_iff hk).mp h) (step_strict hk k)

theorem back_iff {k s a : ℕ} (hk : 0 < k) (hs : k+1 ≤ s) :
    a ≤ back k s ↔ stepRoot k a ≤ s := by
  constructor
  · intro ha
    by_contra! h
    cases a with
    | zero =>
      have := (step_mono hk (Nat.zero_le k)).trans ((step_self hk).le.trans hs)
      omega
    | succ a =>
      have hu : back k s ≤ a := @Nat.sInf_le {t | s < stepRoot k (t+1)} a h
      omega
  · intro h
    by_contra! h'
    exact (not_le_of_gt (back_spec (s := s) hk)) ((step_mono hk h').trans h)

theorem back_bounds {k s : ℕ} (hk : 0 < k) (hs : k+1 ≤ s) :
    k ≤ back k s ∧ back k s < s :=
  ⟨(back_iff hk hs).mpr ((step_self hk).le.trans hs),
    (step_strict hk _).trans_le ((back_iff hk hs).mp le_rfl)⟩

theorem back_far {k s : ℕ} (hk : 0 < k) (hf : farRoot k ≤ s) :
    back k (s+1) = s := by
  have h : k+1 ≤ s+1 := by unfold farRoot at hf; omega
  exact le_antisymm (Nat.le_of_lt_succ (back_bounds hk h).2)
    ((back_iff hk h).mpr (far_step hk hf).le)

/-- At square input (j+1)², start from a cap s on the output root.
    Scan j blocks backwards to find the largest feasible seed. -/
noncomputable def rewind : ℕ → ℕ → ℕ
  | 0, s => s
  | j+1, s => rewind j (back (j+1) s)

theorem rewind_iff {j s m : ℕ} (hm : 0 < m) (hs : j+1 ≤ s) :
    m ≤ rewind j s ↔ rootAt m (j+1) ≤ s := by
  induction j generalizing s with
  | zero => simp [rewind,rootAt,seq,pow_two]
  | succ j ih =>
    have hj : 0 < j+1 := by omega
    rw [rewind,ih (back_bounds hj hs).1,back_iff hj hs,step_walk hm hj]

theorem root_initial {m j : ℕ} (hm : 0 < m) (hf : farRoot j ≤ m) :
    rootAt m (j+1) = m+j := by
  induction j with
  | zero => simp [rootAt,seq,pow_two]
  | succ j ih =>
    have h₁ : farRoot j ≤ m := by unfold farRoot at *; nlinarith
    rw [← step_walk hm (by omega : 0 < j+1),ih h₁,far_step (by omega) (by omega)]
    omega

theorem rewind_far {j m : ℕ} (hf : farRoot j ≤ m) : rewind j (m+j) = m := by
  have hm : 0 < m := by unfold farRoot at hf; omega
  have hi : j+1 ≤ m+j := by omega
  refine le_antisymm ?_ ((rewind_iff hm hi).mpr (root_initial hm hf).le)
  by_contra! h
  have hu := (rewind_iff (m := m+1) (by omega) hi).mp h
  rw [root_initial (by omega) (by omega)] at hu
  omega

noncomputable def merged (j : ℕ) := rewind j (rootAt 2 (j+1))

theorem root_ge (m j : ℕ) (hm : 0 < m) : j+1 ≤ rootAt m (j+1) := by
  have := root_lower m (j+1) hm (by omega)
  omega

theorem merged_iff {j m : ℕ} (hm : 2 ≤ m) :
    m ≤ merged j ↔ seq (m^2) ((j+1)^2-1) = seq 4 ((j+1)^2-1) := by
  have hp : 0 < m := by omega
  rw [merged,rewind_iff hp (root_ge 2 j (by decide))]
  have hl : seq 4 ((j+1)^2-1) ≤ seq (m^2) ((j+1)^2-1) :=
    seq_seed_mono _ (show 2^2 ≤ m^2 from Nat.pow_le_pow_left hm 2)
  have h₁ := root_sq hp (by omega : 0 < j+1)
  have h₂ := root_sq (by decide : 0 < 2) (by omega : 0 < j+1)
  change (rootAt 2 (j+1))^2 = seq 4 ((j+1)^2-1) at h₂
  constructor
  · intro h
    exact le_antisymm (h₁.ge.trans ((Nat.pow_le_pow_left h 2).trans h₂.le)) hl
  · intro h
    exact unsquare (h₁.le.trans (h.le.trans h₂.ge))

theorem merged_mono : Monotone merged := by
  intro a b hab
  have h₂ : 2 ≤ merged a := (merged_iff le_rfl).mpr rfl
  have hab' : (a+1)^2 ≤ (b+1)^2 := Nat.pow_le_pow_left (by omega) 2
  exact (merged_iff h₂).mpr (seq_eq_of_eq_later ((merged_iff h₂).mp le_rfl) (by omega))

theorem merged_limit (j : ℕ) : merged j + j ≤ rootAt 2 (j+1) := by
  have h₂ : 2 ≤ merged j := (merged_iff le_rfl).mpr rfl
  have ha := root_lower (merged j) (j+1) (by omega) (by omega)
  have hb := (rewind_iff (m := merged j) (by omega) (root_ge 2 j (by decide))).mp
    (show merged j ≤ rewind j (rootAt 2 (j+1)) from le_rfl)
  omega

theorem main_iff_merged :
    (type_of% @OMA.S_oeis_a159629.main) ↔ ∀ M : ℕ, ∃ j, M ≤ merged j := by
  constructor
  · intro h M
    obtain ⟨k,hk,he⟩ := (seq_eventually_eq_iff_square_hit _ _).mp (h (M+3) (by omega))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨j, (show M ≤ M+3 by omega).trans ((merged_iff (by omega)).mpr he)⟩
  · intro h m hm
    obtain ⟨j,hj⟩ := h m
    exact (seq_eventually_eq_iff_square_hit _ _).mpr ⟨j+1,by omega,(merged_iff hm.le).mp hj⟩


/-- An offset d counts roots above the reference root 2k.
    A step can decrease the offset by at most one. -/
def DropAt (k d : ℕ) : Prop := stepRoot k (2*k+d) = 2*k+d+1

/-- Both endpoint drops occur, with a constant offset d between them.
    The intervening blocks do not allow a restart from d+1. -/
def Passage (d K j : ℕ) : Prop :=
  ∃ i, K ≤ i ∧ i < j ∧ DropAt i (d+1) ∧
    ∀ t, i < t → t < j →
      stepRoot t (2*t+d) = 2*t+d+2 ∧ ¬ DropAt t (d+1)

theorem passage_restart {k d K : ℕ} (hk : K ≤ k) (h : DropAt k (d+1)) :
    Passage d K (k+1) :=
  ⟨k,hk,by omega,h,fun _ ht hu => by omega⟩

theorem passage_extend {k d K : ℕ} (h : Passage d K k)
    (hs : stepRoot k (2*k+d) = 2*k+d+2) (hn : ¬ DropAt k (d+1)) :
    Passage d K (k+1) := by
  obtain ⟨i,hi,hik,h₀,h₁⟩ := h
  refine ⟨i,hi,by omega,h₀,?_⟩
  intro t ht hu
  rcases (show t ≤ k by omega).eq_or_lt with rfl|hlt
  · exact ⟨hs,hn⟩
  · exact h₁ t ht hlt

/-- Until a completed pair of drops is seen, the offset stays at least d.
    Equality carries the starting time and all intervening transition data. -/
theorem passage_invariant {K m d L : ℕ} (hk : 0 < K) (hm : K+d+2 ≤ m)
    (hn : ∀ j, K ≤ j → j < L → Passage d K j → ¬ DropAt j d)
    (hl : K ≤ L) :
    2*L+d ≤ rootAt m L ∧ (2*L+d = rootAt m L → Passage d K L) := by
  have hp : 0 < m := by omega
  induction L, hl using Nat.le_induction with
  | base =>
    have := root_lower m K hp hk
    exact ⟨by omega,fun h => by omega⟩
  | succ k hk' ih =>
    have hk₀ : 0 < k := by omega
    obtain ⟨ha,hb⟩ := ih (fun j hj hj' => hn j hj (by omega))
    have hw := step_walk hp hk₀
    have hs := step_strict hk₀ (rootAt m k)
    rw [hw] at hs
    rcases ha.eq_or_lt with he|he
    · have hpass := hb he
      have hnd := hn k hk' (by omega) hpass
      unfold DropAt at hnd
      rw [← he] at hw
      refine ⟨by omega,?_⟩
      intro he'
      by_cases h : DropAt k (d+1)
      · exact passage_restart hk' h
      · exact passage_extend hpass (by omega) h
    · refine ⟨by omega,?_⟩
      intro he'
      have hroot : rootAt m k = 2*k+(d+1) := by omega
      rw [hroot] at hw
      exact passage_restart hk' (by unfold DropAt; omega)

theorem base_square_cap {k : ℕ} (hk : 0 < k) : rootAt 2 k ≤ 2*k := by
  have h := seq_base_upper (k^2-1)
  have hp : 0 < k^2 := by positivity
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2)] at h
  apply unsquare
  rw [root_sq (by decide : 0 < 2) hk]
  exact h.trans (by nlinarith)

/-- No completed passage on a tail suffices for permanent separation.
    No bound on the number of individual one-block fits is assumed. -/
theorem passage_separates {K m d : ℕ} (hk : 0 < K) (hd : 0 < d) (hm : K+d+2 ≤ m)
    (h : ∀ j, K ≤ j → Passage d K j → ¬ DropAt j d) (n : ℕ) :
    seq (m^2) (n-1) ≠ seq 4 (n-1) := by
  intro he
  let L := n+K
  have hl : K ≤ L := by dsimp [L]; omega
  have hp : 0 < L := by omega
  have hu : n ≤ L^2 := (show n ≤ L by dsimp [L]; omega).trans (Nat.le_self_pow (by decide) _)
  have hsep := (passage_invariant hk hm (fun j hj _ => h j hj) hl).1
  have hb := base_square_cap hp
  have hx : rootAt m L = rootAt 2 L := by
    unfold rootAt
    rw [seq_eq_of_eq_later he (show n-1 ≤ L^2-1 by omega)]
    rfl
  omega

theorem passages_required (h : type_of% @OMA.S_oeis_a159629.main)
    {d K : ℕ} (hd : 0 < d) (hk : 0 < K) :
    ∃ j ≥ K, Passage d K j ∧ DropAt j d := by
  by_contra! hno
  obtain ⟨N,hN⟩ := h (K+d+2) (by omega)
  exact passage_separates hk hd le_rfl hno (N+1) (hN _ (by omega))


/-- Growth from an arbitrary square input until the explicit supply of
    positions in the current output block is exhausted. -/
theorem prefix_upper {k m h : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hh : h ≤ 2*k) (hb : (h+3)^2 + 7 ≤ 2 * rootAt m k) :
    seq (m^2) (k^2-1+h) ≤ (rootAt m k)^2 + (h+3)^2 + 7 := by
  induction h with
  | zero =>
    rw [Nat.add_zero,root_sq hm hk]
    omega
  | succ h ih =>
    have hx : (h+3)^2 + 7 ≤ (h+1+3)^2 := by nlinarith
    have hu := ih (by omega) (by omega)
    obtain ⟨y,hy,hy',hc⟩ := eight_choices (r := rootAt m k) (x := h+1+3)
      (by omega) (by omega) (interior_label (k := k) (i := h+1) (by omega) hh) (c_le_four _)
    have hp : 0 < k^2 := by positivity
    have hy₀ : seq (m^2) (k^2-1+h) < y := by
      by_cases he : h = 0
      · subst h
        rw [Nat.add_zero,← root_sq hm hk]
        omega
      · have : (h+3)^2 + 7 < (h+1+3)^2 := by nlinarith [show 0 < h by omega]
        omega
    rw [show k^2+(h+1) = k^2-1+h+2 by omega] at hc
    exact (seq_next_min hy₀ hc).trans hy'

/-- If distinct at k², the walks cannot meet in this prefix. The version
    using the actual smaller root can cover more than the universal bound. -/
theorem distinct_prefix {k m p h : ℕ} (hk : 0 < k) (hm : 0 < m) (hp : 0 < p)
    (hr : rootAt m k < rootAt p k) (hh : h ≤ 2*k)
    (hb : (h+3)^2 + 7 ≤ 2 * rootAt m k) :
    seq (m^2) (k^2-1+h) < seq (p^2) (k^2-1+h) := by
  have h₁ := prefix_upper hk hm hh hb
  have h₂ := Nat.pow_le_pow_left (show rootAt m k + 1 ≤ rootAt p k from hr) 2
  have h₃ : (rootAt p k)^2 ≤ seq (p^2) (k^2-1+h) :=
    (root_sq hp hk).le.trans ((seq_strictMono _).monotone (by omega))
  nlinarith

theorem first_meeting_exclusion {k m h : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (hd : seq (m^2) (k^2-1) ≠ seq 4 (k^2-1))
    (hb : (h+3)^2 + 7 ≤ 2*(k+1)) :
    seq 4 (k^2-1+h) < seq (m^2) (k^2-1+h) := by
  have hp : 0 < m := by omega
  have hu : seq 4 (k^2-1) ≤ seq (m^2) (k^2-1) :=
    seq_seed_mono _ (show 2^2 ≤ m^2 from Nat.pow_le_pow_left hm 2)
  have hr : rootAt 2 k < rootAt m k := by
    by_contra! he
    have hs := Nat.pow_le_pow_left he 2
    rw [root_sq hp hk,root_sq (by decide : 0 < 2) hk] at hs
    exact hd (le_antisymm hs hu)
  have hl := root_lower 2 k (by decide) hk
  exact distinct_prefix hk (by decide : 0 < 2) hp hr (by nlinarith) (by omega)

end OMA.S_oeis_a159629
