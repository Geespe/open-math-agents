import OMAStatements.S_oeis_a159629

/-!
# A159629. Correlation bounds and tests on short words

Partial results. The new declarations begin at forwardWindow, after the
earlier A159629Full file. See A159629Far.md for the ordinary analytic proofs,
the scope of the formal checks and the outstanding ordered matching estimate.
-/

/-!
# A159629. Waiting over full square blocks

Partial results for fixed seeds. The new lemmas begin at width, after the
earlier A159629Control file. See A159629Full.md for the ordinary analytic
proofs and the remaining long-range correlation problem.
-/

/-!
# A159629. Fixed seeds and comparison of cumulative skip counts

Partial results. The new declarations start at rootGap, after the previous
A159629Markers file. The analytic arguments are in A159629Control.md.
The integer lemmas about residues and steps do not depend on any claims
about the asymptotic behavior of the walks.
-/

/-!
# A159629. Cumulative skips at square offsets

Partial results. The earlier A159629WaitSum statements are included first.
The new finite lemmas start at wait_diff_step. The arithmetic for
small_gap_discrepancy takes congruences as hypotheses. The finite word
enumeration, sieve, analytic estimates and density arguments are separate.
-/

/-!
# The cost of waiting for sums of two squares in OEIS A159629

Partial results only. The general statement remains unresolved.
The contributions in namespace Waits follow the preliminaries from
A159629Contacts.lean, A159629Copies.lean and the sources credited below.
For the exact one-block criterion see fits_iff_budget.
For the whole walk see frequency, prefix_sum and all_seeds_upper.
For the threshold at the line 4n see prefix_charge and above_charge.
The CRT construction and the asymptotic estimates in the note are outside Lean.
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
end OMA.S_oeis_a159629

namespace OMA.S_oeis_a159629.Waits
noncomputable section

/-- Skip counts on each of the two sorts of steps. The initial value is f 0. -/
def gap (f : ℕ → ℕ) (i : ℕ) := f (i+1) - f i - 1
def waitTwo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => waitTwo f i + if c (f (i+1)) = 2 then gap f i else 0
def waitOther (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => waitOther f i + if c (f (i+1)) = 2 then 0 else gap f i

theorem wait_split (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) :
    f n = f 0 + n + waitTwo f n + waitOther f n := by
  induction n with
  | zero => simp [waitTwo, waitOther]
  | succ n ih =>
    have : f n < f (n+1) := hf (by omega)
    rw [waitTwo,waitOther]
    unfold gap
    split <;> omega

/-- Number of non-2 positions in [1,x]. -/
def rank : ℕ → ℕ
  | 0 => 0
  | x+1 => rank x + if c (x+1) = 2 then 0 else 1

theorem rank_mono : Monotone rank := by
  apply monotone_nat_of_le_succ
  intro i
  rw [rank]
  exact Nat.le_add_right _ _

theorem rank_plain {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a < i → i ≤ b → c i ≠ 2) : rank b + a = rank a + b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have := ih (fun i hi hi' => h i hi (by omega))
    rw [rank,if_neg (h (b+1) (by omega) le_rfl)]
    omega

/-- Steps spent requesting a non-2 and skipping another non-2. -/
def mixed (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mixed f i + if c (f (i+1)) = 2 then 0 else rank (f (i+1)) - rank (f i) - 1

/-- Input starts at a and output starts at b. -/
def readFrom (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => sInf {t : ℕ | readFrom a b i < t ∧ c t = c (a+i+1)}

theorem read_step (a b i : ℕ) :
    readFrom a b i < readFrom a b (i+1) ∧ c (readFrom a b (i+1)) = c (a+i+1) := by
  rw [readFrom]
  exact @Nat.sInf_mem {t : ℕ | readFrom a b i < t ∧ c t = c (a+i+1)}
    (c_class_unbounded (by omega) _)

theorem read_min {a b i t : ℕ} (ht : readFrom a b i < t) (hc : c t = c (a+i+1)) :
    readFrom a b (i+1) ≤ t := by
  rw [readFrom]
  exact @Nat.sInf_le {t : ℕ | readFrom a b i < t ∧ c t = c (a+i+1)} t ⟨ht,hc⟩

theorem read_inc (a b : ℕ) : StrictMono (readFrom a b) :=
  strictMono_nat_of_lt_succ fun i => (read_step a b i).1

theorem rank_two {a b i : ℕ} (hc : c (readFrom a b (i+1)) = 2) :
    rank (readFrom a b (i+1)) = rank (readFrom a b i) + gap (readFrom a b) i := by
  obtain ⟨hlt,he⟩ := read_step a b i
  have h : ∀ t, readFrom a b i < t → t ≤ readFrom a b (i+1)-1 → c t ≠ 2 := by
    intro t ht hu hh
    have := read_min ht (hh.trans (hc.symm.trans he))
    omega
  have hp := rank_plain (by omega) h
  unfold gap
  generalize readFrom a b (i+1) = y at hlt hc hp ⊢
  cases y with
  | zero => omega
  | succ y =>
    rw [rank,if_pos hc]
    simp only [Nat.add_sub_cancel] at hp
    omega

/-- Exact accounting after removing every output of label 2. -/
theorem rank_account (a b n : ℕ) :
    rank (readFrom a b n) + rank a =
      rank b + rank (a+n) + waitTwo (readFrom a b) n + mixed (readFrom a b) n := by
  induction n with
  | zero => simp [readFrom,waitTwo,mixed]
  | succ n ih =>
    obtain ⟨hlt,he⟩ := read_step a b n
    rw [waitTwo,mixed,← Nat.add_assoc a n 1,rank,← he]
    by_cases hc : c (readFrom a b (n+1)) = 2
    · rw [if_pos hc,if_pos hc,if_pos hc,rank_two hc]
      omega
    · rw [if_neg hc,if_neg hc,if_neg hc]
      have hgt : rank (readFrom a b n) < rank (readFrom a b (n+1)) := by
        generalize readFrom a b (n+1) = y at hlt hc ⊢
        cases y with
        | zero => omega
        | succ y =>
          rw [rank,if_neg hc]
          exact Nat.lt_succ_of_le (rank_mono (Nat.le_of_lt_succ hlt))
      omega

def block (k r : ℕ) := readFrom (k^2) (r^2)
def marks (k : ℕ) := 2*k - (rank (k^2+2*k) - rank (k^2))
def budget (k r : ℕ) := waitTwo (block k r) (2*k) + mixed (block k r) (2*k)

theorem rank_bound (a n : ℕ) : rank (a+n) ≤ rank a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,rank]
    split <;> omega

theorem marks_spec (k : ℕ) : rank (k^2+2*k) + marks k = rank (k^2) + 2*k := by
  have := rank_bound (k^2) (2*k)
  have := rank_mono (Nat.le_add_right (k^2) (2*k))
  unfold marks
  omega

theorem fits_iff_end (k r : ℕ) :
    Fits k r ↔ block k r (2*k) ≤ r^2+2*r := by
  constructor
  · rintro ⟨f,hf,h₀,h₁,hc⟩
    have h (j : ℕ) (hj : j ≤ 2*k) : readFrom (k^2) (r^2) j ≤ f j := by
      induction j with
      | zero => exact h₀
      | succ j ih =>
        apply read_min ((ih (by omega)).trans_lt (hf (Nat.lt_succ_self j)))
        rw [Nat.add_assoc]
        exact hc _ hj (by omega)
    have := (h (2*k) le_rfl).trans_lt (hf (show 2*k < 2*k+1 by omega))
    unfold block
    rw [show (r+1)^2 = r^2+2*r+1 by ring] at h₁
    omega
  · intro he
    refine ⟨block k r,read_inc _ _,le_rfl,?_,?_⟩
    · apply read_min
      · unfold block at he
        nlinarith
      · rw [show k^2+2*k+1 = (k+1)^2 by ring]
        exact ((c_eq_one_iff _).mpr ⟨r+1,by omega,rfl⟩).trans
          ((c_eq_one_iff _).mpr ⟨k+1,by omega,rfl⟩).symm
    · rintro (_|j) hj hj'
      · omega
      · rw [← Nat.add_assoc]
        exact (read_step _ _ j).2

theorem fits_iff_budget (k r : ℕ) :
    Fits k r ↔ budget k r + 2*k + marks r ≤ 2*r + marks k := by
  have hr : rank (r^2+2*r) < rank (r^2+2*r+1) := by
    rw [rank]
    have hc := (c_eq_one_iff (r^2+2*r+1)).mpr ⟨r+1,by omega,by ring⟩
    rw [if_neg (by omega : c (r^2+2*r+1) ≠ 2)]
    omega
  have eqn := rank_account (k^2) (r^2) (2*k)
  have := marks_spec k
  have := marks_spec r
  rw [fits_iff_end]
  unfold budget block
  constructor
  · intro h
    have := rank_mono h
    omega
  · intro h
    by_contra! he
    have := rank_mono (show r^2+2*r+1 ≤ readFrom (k^2) (r^2) (2*k) by omega)
    omega

theorem necessary (hmain : type_of% @OMA.S_oeis_a159629.main) (K : ℕ) :
    ∃ k ≥ K, budget k (2*k+1) + marks (2*k+1) ≤ 2*k+2 + marks k := by
  obtain ⟨k,hk,he⟩ := fits_unbounded_of_main hmain 1 (by decide) K
  have := (fits_iff_budget _ _).mp he
  exact ⟨k,hk,by omega⟩

theorem disproof_of_wait (K : ℕ) (h : ∀ k ≥ K,
    2*k+2 + marks k < waitTwo (block k (2*k+1)) (2*k) + marks (2*k+1)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro he
  obtain ⟨k,hk,hb⟩ := necessary he K
  have := h k hk
  unfold budget at hb
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

-- From A159629Copies.lean, with the namespace changed.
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



def prefixTwo (m n : ℕ) := waitTwo (seq (m^2)) (n-1)
def requests (n : ℕ) := n - rank n

theorem prefix_next {n : ℕ} (m : ℕ) (hn : 0 < n) (hc : c (n+1) ≠ 2) :
    prefixTwo m (n+1) = prefixTwo m n ∧ requests (n+1) = requests n := by
  constructor
  · cases n with
    | zero => omega
    | succ n =>
      change waitTwo (seq (m^2)) (n+1) = waitTwo (seq (m^2)) n
      rw [waitTwo,(seq_next_mem _ _).2,if_neg hc,add_zero]
  · unfold requests
    rw [rank,if_neg hc]
    omega

/-- Plateaux of arbitrary length, at common input times for all seeds. -/
theorem joint_plateau (H L : ℕ) :
    ∃ a > L, ∀ j ≤ H, requests (a+j) = requests a ∧
      ∀ m, prefixTwo m (a+j) = prefixTwo m a := by
  let T := 8*H.factorial^2*(H+L+2)
  have hp := Nat.factorial_pos H
  have ht : H+L+2 ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
  let a := T-(H+1)
  have hd : a+H+1 = T := by dsimp [a]; omega
  refine ⟨a, by omega, ?_⟩
  intro j hj
  induction j with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hv : 8*(H-j)^2 ∣ T :=
      dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 8
        (pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) (by omega : H-j ≤ H)) 2)) _
    have h := before_multiple (by omega : 0 < H-j) (by omega : 0 < T) hv
    rw [show T-(H-j) = a+j+1 by omega] at h
    rw [← Nat.add_assoc]
    exact ⟨(prefix_next 1 (by omega : 0 < a+j) (by omega)).2.trans h₁,
      fun m => (prefix_next m (by omega : 0 < a+j) (by omega)).1.trans (h₂ m)⟩

/-- Independent of whether the matched endpoint is charged, the error from
    the length cannot be bounded on any tail, even for one fixed seed. -/
theorem unbounded_error (m w B L : ℕ) :
    ∃ n > L, n+B < prefixTwo m n + w * requests n ∨
      prefixTwo m n + w * requests n + B < n := by
  obtain ⟨a,ha,h⟩ := joint_plateau (2*B+1) L
  obtain ⟨h₁,h₂⟩ := h (2*B+1) le_rfl
  by_cases hb : a+B < prefixTwo m a + w * requests a
  · exact ⟨a,ha,Or.inl hb⟩
  · refine ⟨a+(2*B+1),by omega,Or.inr ?_⟩
    rw [h₁,h₂ m]
    omega

/-- Agreement would make the differences between the cumulative counts
    constant on a tail. -/
theorem constant_if_meet {m n : ℕ} (hn : 0 < n)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) (t : ℕ) (ht : n ≤ t) :
    prefixTwo m t + prefixTwo 2 n = prefixTwo 2 t + prefixTwo m n := by
  induction t, ht using Nat.le_induction with
  | base => omega
  | succ t ht ih =>
    have h₀ := seq_eq_of_eq_later he (show n-1 ≤ t-1 by omega)
    have h₁ := seq_eq_of_eq_later he (show n-1 ≤ t-1+1 by omega)
    unfold prefixTwo at *
    rw [show t+1-1 = t-1+1 by omega, waitTwo, waitTwo]
    unfold gap
    rw [h₁,h₀]
    norm_num at *
    omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

def count (a n : ℕ) := n - (rank (a+n) - rank a)

lemma count_next (a n : ℕ) : count a (n+1) =
    count a n + if c (a+n+1) = 2 then 1 else 0 := by
  have := rank_bound a n
  have := rank_mono (Nat.le_add_right a n)
  unfold count
  rw [← Nat.add_assoc,rank]
  split <;> omega

lemma quick {z y : ℕ} (hl : 2 < z) (hu : z ≤ 4) :
    ∃ t, y < t ∧ t ≤ y+8 ∧ c t = z := by
  interval_cases z
  · exact ⟨y+1+(3+8-(y+1)%8)%8,by omega,by omega,three_label (by omega)⟩
  · let t := y+1+(7+8-(y+1)%8)%8
    exact ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,
      le_antisymm (c_le_four t) (seven_large (by dsimp [t]; omega))⟩

lemma marked {r x : ℕ} (hx : 0 < x) (hr : x^2 ≤ 2*r) :
    c (r^2+x^2) = 2 := by
  have hl := interior_label (k := r) (i := x^2) (by positivity) hr
  have hu : c (r^2+x^2) ≤ 2 :=
    @Nat.sInf_le {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = r^2+x^2} 2
      ⟨![r,x], by simp [Fin.sum_univ_succ]⟩
  omega

/-- After advancing at most d² from a square, the next 2 is close,
    including when the walk has already crossed a newer square. -/
theorem next_two {y r d : ℕ} (hl : r^2 ≤ y) (hu : y ≤ r^2+d^2) :
    ∃ t, y < t ∧ t ≤ y+2*d+2 ∧ c t = 2 := by
  let s := y.sqrt
  have hs : s^2 ≤ y := by rw [sq]; exact Nat.sqrt_le _
  have hs' : y < (s+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hr : r ≤ s := by
    by_contra! he
    have := Nat.pow_le_pow_left (show s+1 ≤ r by omega) 2
    omega
  have hr' := Nat.pow_le_pow_left hr 2
  let v := (y-s^2).sqrt
  have hv : v^2 ≤ y-s^2 := by rw [sq]; exact Nat.sqrt_le _
  have hv' : y-s^2 < (v+1)^2 := by rw [sq (v+1)]; exact Nat.lt_succ_sqrt (y-s^2)
  have hd : v ≤ d := unsquare (by omega)
  by_cases h : (v+1)^2 ≤ 2*s
  · exact ⟨s^2+(v+1)^2,by omega,by nlinarith [show v^2+s^2 ≤ y by omega],
      marked (by omega) h⟩
  · exact ⟨(s+1)^2+1,by omega,by nlinarith [show v^2+s^2 ≤ y by omega],
      marked (x := 1) (by decide) (by norm_num; omega)⟩

lemma block_inc (k r : ℕ) : StrictMono (block k r) := read_inc _ _

lemma block_step (k r i : ℕ) : block k r i < block k r (i+1) ∧
    c (block k r (i+1)) = c (k^2+i+1) := read_step _ _ i

lemma other_step {k r i : ℕ} (hi : i < 2*k) (ht : c (k^2+i+1) ≠ 2) :
    block k r (i+1) ≤ block k r i + 8 := by
  have hl := interior_label (k := k) (i := i+1) (by omega) (by omega)
  rw [← Nat.add_assoc] at hl
  obtain ⟨t,h₁,h₂,h₃⟩ := quick (y := block k r i)
    (by omega : 2 < c (k^2+i+1)) (c_le_four _)
  exact (read_min (a := k^2) (b := r^2) h₁ h₃).trans h₂

theorem other_le {k r n : ℕ} (hn : n ≤ 2*k) :
    waitOther (block k r) n ≤ 7*n := by
  induction n with
  | zero => simp [waitOther]
  | succ n ih =>
    have h := ih (by omega)
    rw [waitOther,(block_step k r n).2]
    split
    · omega
    · rename_i he
      have := other_step (r := r) (by omega : n < 2*k) he
      unfold gap
      omega

theorem span_bound {k r q n : ℕ} (hq : 16*k ≤ q^2) (hn : n ≤ 2*k) :
    block k r n + 8*(2*k-n) ≤ r^2 + (count (k^2) n + q)^2 := by
  induction n with
  | zero =>
    have h₀ : block k r 0 = r^2 := rfl
    rw [h₀, show count (k^2) 0 = 0 by simp [count],zero_add]
    omega
  | succ n ih =>
    have h := ih (by omega)
    rw [count_next]
    split
    · rename_i he
      have lo : r^2 ≤ block k r n := (block_inc k r).monotone (Nat.zero_le n)
      obtain ⟨t,h₁,h₂,h₃⟩ := next_two lo (by omega :
        block k r n ≤ r^2 + (count (k^2) n + q)^2)
      have h₄ : block k r (n+1) ≤ t :=
        read_min (a := k^2) (b := r^2) h₁ (h₃.trans he.symm)
      rw [show (count (k^2) n+1+q)^2 =
        (count (k^2) n+q)^2 + 2*(count (k^2) n+q)+1 by ring]
      omega
    · rename_i he
      rw [add_zero]
      have := other_step (r := r) (by omega : n < 2*k) he
      omega

theorem wait_upper {k r q : ℕ} (hq : 16*k ≤ q^2) :
    waitTwo (block k r) (2*k) + 2*k ≤ (marks k + q)^2 := by
  have hu := span_bound (r := r) hq (le_refl (2*k))
  have h := wait_split _ (block_inc k r) (2*k)
  rw [show block k r 0 = r^2 by rfl] at h
  rw [show count (k^2) (2*k) = marks k by rfl] at hu
  omega

/-- If all target 2s encountered are at square offsets, the j-th one
    must land at least j² places after the start. -/
theorem sparse_lower {k r n : ℕ} (hn : n ≤ 2*k)
    (hs : ∀ u, 0 < u → u ≤ (marks k)^2 → c (r^2+u) = 2 → ∃ x : ℕ, x^2 = u) :
    r^2 + (count (k^2) n)^2 ≤ block k r n := by
  induction n with
  | zero => simp [count,block,readFrom]
  | succ n ih =>
    have h := ih (by omega)
    obtain ⟨hlt,hc⟩ := block_step k r n
    have hm : count (k^2) (n+1) ≤ marks k := by
      have aux (t : ℕ) (ht : n+1 ≤ t) : count (k^2) (n+1) ≤ count (k^2) t := by
        induction t, ht using Nat.le_induction with
        | base => exact le_rfl
        | succ t ht hi =>
          rw [count_next (k^2) t]
          omega
      exact aux _ hn
    rw [count_next] at hm ⊢
    by_cases he : c (k^2+n+1) = 2
    · rw [if_pos he] at hm ⊢
      have hh := Nat.pow_le_pow_left hm 2
      by_cases hy : block k r (n+1) ≤ r^2+(marks k)^2
      · have hy' : r^2+(block k r (n+1)-r^2) = block k r (n+1) := by omega
        obtain ⟨x,hx⟩ := hs (block k r (n+1)-r^2) (by omega) (by omega)
          (by rw [hy',hc,he])
        have hl : count (k^2) n < x := by
          by_contra! hg
          have := Nat.pow_le_pow_left hg 2
          omega
        have := Nat.pow_le_pow_left (show count (k^2) n+1 ≤ x by omega) 2
        omega
      · omega
    · rw [if_neg he,add_zero]
      omega

theorem wait_lower {k r : ℕ}
    (hs : ∀ u, 0 < u → u ≤ (marks k)^2 → c (r^2+u) = 2 → ∃ x : ℕ, x^2 = u) :
    (marks k)^2 ≤ waitTwo (block k r) (2*k) + 16*k := by
  have h := wait_split _ (block_inc k r) (2*k)
  rw [show block k r 0 = r^2 by rfl] at h
  have := other_le (r := r) (le_refl (2*k))
  have hu : r^2+(marks k)^2 ≤ block k r (2*k) := sparse_lower (le_refl _) hs
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

theorem read_walk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (i : ℕ) :
    block k (rootAt m k) i = seq (m^2) (k^2-1+i) := by
  have hp : 0 < k^2 := by positivity
  induction i with
  | zero => exact root_sq hm hk
  | succ i ih =>
    rw [← Nat.add_assoc]
    have hidx : k^2-1+i+2 = k^2+i+1 := by omega
    obtain ⟨hl,hc⟩ := seq_next_mem (m^2) (k^2-1+i)
    obtain ⟨hl',hc'⟩ := block_step k (rootAt m k) i
    rw [hidx] at hc
    rw [ih] at hl'
    apply le_antisymm
    · apply read_min
      · change block k (rootAt m k) i < _
        rwa [ih]
      · exact hc
    · exact seq_next_min hl' (hc'.trans (congrArg c hidx.symm))

theorem split_steps {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (i : ℕ) :
    prefixTwo m (k^2+i) =
      prefixTwo m (k^2) + waitTwo (block k (rootAt m k)) i := by
  have hp : 0 < k^2 := by positivity
  unfold prefixTwo
  rw [show k^2+i-1 = k^2-1+i by omega]
  induction i with
  | zero => simp [waitTwo]
  | succ i ih =>
    rw [← Nat.add_assoc,waitTwo,waitTwo,ih]
    unfold gap
    rw [read_walk hm hk (i+1),read_walk hm hk i,← Nat.add_assoc (k^2-1) i 1, Nat.add_assoc]

theorem split_block {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    prefixTwo m ((k+1)^2) =
      prefixTwo m (k^2) + waitTwo (block k (rootAt m k)) (2*k) := by
  have hc : c (k^2+2*k+1) = 1 := (c_eq_one_iff _).mpr ⟨k+1,by omega,by ring⟩
  rw [show (k+1)^2 = k^2+2*k+1 by ring,
    (prefix_next m (by positivity : 0 < k^2+2*k) (by omega)).1,split_steps hm hk]

theorem prefix_sum {m : ℕ} (hm : 0 < m) (K : ℕ) :
    prefixTwo m ((K+1)^2) =
      ∑ j ∈ range K, waitTwo (block (j+1) (rootAt m (j+1))) (2*(j+1)) := by
  induction K with
  | zero => simp [prefixTwo,waitTwo]
  | succ K ih =>
    rw [sum_range_succ,split_block hm (by omega : 0 < K+1),ih]

def pad (k : ℕ) := (16*k).sqrt + 1

theorem all_seeds_upper {m : ℕ} (hm : 0 < m) (K : ℕ) :
    prefixTwo m ((K+1)^2) ≤ ∑ j ∈ range K, (marks (j+1) + pad (j+1))^2 := by
  rw [prefix_sum hm]
  apply sum_le_sum
  intro j _
  have hp : 16*(j+1) ≤ (pad (j+1))^2 := by
    rw [sq]
    exact Nat.le_of_lt (Nat.lt_succ_sqrt _)
  exact (Nat.le_add_right _ _).trans (wait_upper hp)

theorem sparse_seed_lower {m K : ℕ} (hm : 0 < m) (hb : farRoot K ≤ m)
    (hs : ∀ j < K, ∀ u, 0 < u → u ≤ (marks (j+1))^2 →
      c ((m+j)^2+u) = 2 → ∃ x : ℕ, x^2 = u) :
    (∑ j ∈ range K, (marks (j+1))^2) ≤
      prefixTwo m ((K+1)^2) + ∑ j ∈ range K, 16*(j+1) := by
  rw [prefix_sum hm,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hq : farRoot j ≤ m := by
    unfold farRoot at hb ⊢
    nlinarith [Nat.pow_le_pow_left (Nat.le_of_lt hj') 2]
  rw [root_initial hm hq]
  exact wait_lower (hs j hj')

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

lemma requests_next (n : ℕ) :
    requests (n+1) = requests n + if c (n+1) = 2 then 1 else 0 := by
  have h := rank_bound 0 n
  simp [rank] at h
  unfold requests
  rw [rank]
  split <;> omega

lemma requests_mono : Monotone requests := by
  apply monotone_nat_of_le_succ
  intro n
  rw [requests_next]
  omega

lemma same_plateau {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (he : requests i = requests j) (m : ℕ) :
    prefixTwo m i = prefixTwo m j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h := requests_mono hj
    rw [requests_next] at he
    have hc : c (j+1) ≠ 2 := by
      intro hh
      rw [if_pos hh] at he
      omega
    exact (ih (by omega)).trans (prefix_next m (by omega) hc).1.symm

def closeTimes (m w B L H : ℕ) :=
  (Icc (L+1) (L+H)).filter fun i =>
    i ≤ prefixTwo m i + w*requests i + B ∧ prefixTwo m i + w*requests i ≤ i+B

/-- At most 2B+1 near-equalities per constant-count interval, uniformly
    over the seed, the window and the cost assigned to a success. -/
theorem frequency (m w B L H : ℕ) :
    (closeTimes m w B L H).card ≤
      (requests (L+H) - requests L + 1) * (2*B+1) := by
  let F (i : ℕ) := (requests i - requests L,
    prefixTwo m i + w*requests i + B - i)
  let T := range (requests (L+H) - requests L + 1) ×ˢ range (2*B+1)
  have hcard : T.card = (requests (L+H) - requests L + 1) * (2*B+1) := by
    simp [T]
  rw [← hcard]
  apply card_le_card_of_injOn F
  · intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨hil,hih⟩ := mem_Icc.mp hi
    have := requests_mono hih
    simp only [T,F,mem_coe,mem_product,mem_range]
    exact ⟨by omega,by omega⟩
  · intro i hi j hj he
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨hj,h₃,h₄⟩ := mem_filter.mp hj
    have hil := (mem_Icc.mp hi).1
    have hjl := (mem_Icc.mp hj).1
    have := requests_mono (show L ≤ i by omega)
    have := requests_mono (show L ≤ j by omega)
    simp only [F,Prod.mk.injEq] at he
    have hc : requests i = requests j := by omega
    have hf : prefixTwo m i = prefixTwo m j := by
      rcases le_total i j with h | h
      · exact same_plateau (by omega) h hc m
      · exact (same_plateau (by omega) h hc.symm m).symm
    rw [hf,hc] at h₁ he
    omega

theorem equality_count (m N : ℕ) :
    ((Icc 1 N).filter fun i => prefixTwo m i = i).card ≤ requests N + 1 := by
  have := frequency m 0 0 0 N
  have h : requests 0 = 0 := rfl
  simpa [closeTimes,h,← le_antisymm_iff,eq_comm] using this

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

/-- All non-square input skips in a complete block. -/
def interiorCost (m k : ℕ) :=
  waitTwo (block k (rootAt m k)) (2*k) + waitOther (block k (rootAt m k)) (2*k)

def otherTotal (m K : ℕ) :=
  ∑ j ∈ range K, waitOther (block (j+1) (rootAt m (j+1))) (2*(j+1))

def potential (m k : ℕ) := (rootAt m k - k)^2

/-- The previous output square cannot still lie strictly ahead of the
    greedy walk immediately before an input square. -/
theorem previous_square {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (rootAt m (k+1)-1)^2 ≤ block k (rootAt m k) (2*k) := by
  let s := rootAt m (k+1)
  have hs : 1 < s := by
    have := root_lower m (k+1) hm (by omega)
    dsimp [s]
    omega
  by_contra! he
  have hc : c ((s-1)^2) = c (k^2+2*k+1) := by
    rw [show k^2+2*k+1 = (k+1)^2 by ring]
    exact ((c_eq_one_iff _).mpr ⟨s-1,by omega,rfl⟩).trans
      ((c_eq_one_iff _).mpr ⟨k+1,by omega,rfl⟩).symm
  have h : block k (rootAt m k) (2*k+1) ≤ (s-1)^2 :=
    read_min (a := k^2) (b := (rootAt m k)^2) he hc
  have hp : 0 < k^2 := by positivity
  rw [read_walk hm hk,show k^2-1+(2*k+1) = (k+1)^2-1 by
    rw [show (k+1)^2 = k^2+2*k+1 by ring]; omega,
    ← root_sq hm (by omega : 0 < k+1)] at h
  have : s ≤ s-1 := unsquare h
  omega

/-- Crossing extra squares costs at least the increase of the squared
    difference of roots, with a further charge on increments above two. -/
theorem one_block_charge {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    potential m (k+1) + 2*k*(rootAt m (k+1)-rootAt m k-2) ≤
      potential m k + interiorCost m k := by
  let r := rootAt m k
  let s := rootAt m (k+1)
  have hr : k ≤ r := by
    have := root_lower m k hm hk
    dsimp [r]
    omega
  have hs : r < s := by
    have h := step_strict hk (rootAt m k)
    rwa [step_walk hm hk] at h
  have hb : (s-1)^2 ≤ r^2 + 2*k + interiorCost m k := by
    have h := wait_split _ (block_inc k r) (2*k)
    rw [show block k r 0 = r^2 by rfl, Nat.add_assoc (r^2+2*k)] at h
    exact (previous_square hm hk).trans_eq h
  change (s-(k+1))^2 + 2*k*(s-r-2) ≤ (r-k)^2 + interiorCost m k
  by_cases h : s = r+1
  · rw [show s-(k+1) = r-k by omega, show s-r-2 = 0 by omega,mul_zero,add_zero]
    exact Nat.le_add_right _ _
  · let x := r-k
    let z := s-(k+1)
    have h₁ : (s-1)^2 = (k+z)^2 := by rw [show s-1=k+z by dsimp [z]; omega]
    have h₂ : r^2 = (k+x)^2 := by rw [show k+x=r by dsimp [x]; omega]
    have h₃ : z = x + 1 + (s-r-2) := by dsimp [x,z]; omega
    rw [h₁,h₂] at hb
    change z^2 + 2*k*(s-r-2) ≤ x^2 + interiorCost m k
    nlinarith only [hb,congrArg (fun u : ℕ => 2*k*u) h₃]

def jumps (m K : ℕ) :=
  ∑ j ∈ range K, 2*(j+1)*(rootAt m (j+1+1)-rootAt m (j+1)-2)

theorem prefix_charge {m : ℕ} (hm : 0 < m) (K : ℕ) :
    potential m (K+1) + jumps m K ≤
      (m-1)^2 + prefixTwo m ((K+1)^2) + otherTotal m K := by
  induction K with
  | zero =>
    have h : rootAt m 1 = m := by simp [rootAt,seq,pow_two]
    simp [potential,h,jumps,prefixTwo,waitTwo,otherTotal]
  | succ K ih =>
    have hx := one_block_charge hm (by omega : 0 < K+1)
    rw [split_block hm (by omega : 0 < K+1)]
    unfold interiorCost at hx
    unfold jumps otherTotal at ih ⊢
    rw [sum_range_succ,sum_range_succ]
    omega

/-- If the upper walk is still above the linear bound at a square input,
    at least a full input length of non-square skips is needed, up to
    an initial constant. -/
theorem above_charge {m K : ℕ} (hm : 0 < m)
    (hh : 4*(K+1)^2 < seq (m^2) ((K+1)^2-1)) :
    (K+2)^2 + jumps m K ≤ (m-1)^2 + prefixTwo m ((K+1)^2) + otherTotal m K := by
  have hr : 2*(K+1) < rootAt m (K+1) := by
    rw [← root_sq hm (by omega : 0 < K+1)] at hh
    by_contra! he
    have := Nat.pow_le_pow_left he 2
    nlinarith
  exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left
    (show K+2 ≤ rootAt m (K+1)-(K+1) by omega) 2) _) (prefix_charge hm K)

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

theorem wait_diff_step (m n : ℕ) (hn : 0 < n) :
    prefixTwo m (n+1) = prefixTwo m n +
      if c (n+1) = 2 then gap (seq (m^2)) (n-1) else 0 := by
  cases n with
  | zero => omega
  | succ n =>
    change waitTwo (seq (m^2)) (n+1) = waitTwo (seq (m^2)) n + _
    rw [waitTwo,(seq_next_mem _ _).2]
    rfl

/-- Natural-number formulation of a constant difference of cumulative waits. -/
def flatFrom (m b N : ℕ) : Prop :=
  ∀ t ≥ N, prefixTwo m t + prefixTwo b N = prefixTwo b t + prefixTwo m N

theorem flat_iff (m b N : ℕ) (hN : 0 < N) :
    flatFrom m b N ↔ ∀ n ≥ N, c (n+1) = 2 →
      gap (seq (m^2)) (n-1) = gap (seq (b^2)) (n-1) := by
  constructor
  · intro h n hn hc
    have hx := h n hn
    have hy := h (n+1) (by omega)
    rw [wait_diff_step m n (by omega),wait_diff_step b n (by omega),if_pos hc,if_pos hc] at hy
    omega
  · intro h t ht
    induction t, ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      rw [wait_diff_step m t (by omega),wait_diff_step b t (by omega)]
      by_cases hc : c (t+1) = 2
      · rw [if_pos hc,if_pos hc,h t ht hc]
        omega
      · rw [if_neg hc,if_neg hc]
        omega

theorem flat_block {m b N k : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hk : 0 < k) (hN : N ≤ k^2) (h : flatFrom m b N) (i : ℕ) :
    waitTwo (block k (rootAt m k)) i = waitTwo (block k (rootAt b k)) i := by
  have hx := h _ hN
  have hy := h (k^2+i) (by omega)
  rw [split_steps hm hk,split_steps hb hk] at hy
  omega

/-- A finite discrepancy after any cutoff suffices. The witness seed is fixed. -/
theorem disproof_of_prefix {m : ℕ} (hm : 2 < m)
    (h : ∀ K, ∃ k > K, ∃ i, waitTwo (block k (rootAt m k)) i ≠
        waitTwo (block k (rootAt 2 k)) i) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro hmain
  obtain ⟨N,hN⟩ := hmain m hm
  obtain ⟨k,hk,i,hi⟩ := h N
  have hn := Nat.le_self_pow (by decide : 2 ≠ 0) k
  exact hi (flat_block (by omega : 0 < m) (by decide) (by omega : 0 < k)
    (show N+1 ≤ k^2 by omega) (constant_if_meet (by omega) (hN (N+1) (by omega))) i)

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

-- From A159629Contacts.lean in a separate namespace.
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



theorem capacity_period (q a : ℕ) :
    capacity q (a+4^q) = capacity q a + capacity q (4^q) := by
  induction q generalizing a with
  | zero => simp [capacity]
  | succ q ih =>
    rw [capacity,capacity,capacity,pow_succ,
      show (a+4^q*4)/4 = a/4+4^q by omega,
      show (4^q*4)/4 = 4^q by omega,ih]
    omega

/-- Over a sufficiently long match with small displacement variation,
    the range of possible displacements must meet a multiple of 4^q. -/
theorem multiple_in_range {x a b l q : ℕ} {D : ℕ → ℕ}
    (hm : Monotone D) (hab : a ≤ b) (hw : b < a+4^q)
    (hl : (6*q+2)*4^q < l)
    (hh : ∀ i < l, a ≤ D i ∧ D i ≤ b ∧ c (x+i) = c (x+i+D i)) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ 4^q ∣ d := by
  by_contra! h
  have ha : 0 < a := by
    by_contra! he
    exact h a le_rfl hab (by rw [show a = 0 by omega]; exact dvd_zero _)
  have hx := offset_budget (q := q) (x := x) (a := a-1) (b := b) (l := l)
    (by omega) hm (by
      intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := hh i hi
      exact ⟨by omega,h₂,h _ h₁ h₂,h₃⟩)
  have hy := capacity_mono q (show b ≤ (a-1)+4^q by omega)
  rw [capacity_period] at hy
  have := capacity_bound q (4^q)
  omega

/-- The displacement forced by mapping j² to (j+t)² inside square blocks. -/
def delta (k r j t : ℕ) := r^2-k^2 + 2*j*t + t^2

lemma delta_add (k r j t i : ℕ) :
    delta k r (j+i) t = delta k r j t + 2*i*t := by unfold delta; ring

lemma marker_multiple {k r j t q : ℕ} (hr : k ≤ r)
    (hw : 2*t < 4^q) (hl : (6*q+2)*4^q < 2*j)
    (h₁ : block k r (j^2) = r^2+(j+t)^2)
    (h₂ : block k r ((j+1)^2) = r^2+(j+1+t)^2) :
    ∃ d, delta k r j t ≤ d ∧ d ≤ delta k r j t + 2*t ∧ 4^q ∣ d := by
  let D := fun i => block k r i - (k^2+i)
  have hm : Monotone D := shift_mono (block_inc k r) (k^2)
  have hr' := Nat.pow_le_pow_left hr 2
  have ha : D (j^2) = delta k r j t := by
    dsimp [D,delta]
    rw [h₁, show (j+t)^2 = j^2+2*j*t+t^2 by ring]
    omega
  have hb : D ((j+1)^2) = delta k r j t + 2*t := by
    rw [show 2*t = 2*1*t by ring,← delta_add]
    dsimp [D,delta]
    rw [h₂, show (j+1+t)^2 = (j+1)^2+2*(j+1)*t+t^2 by ring]
    omega
  apply multiple_in_range (x := k^2+j^2+1) (D := fun i => D (j^2+1+i))
    (fun i l h => hm (Nat.add_le_add_left h _)) (by omega) (by omega) hl
  intro i hi
  have hsq : (j+1)^2 = j^2+2*j+1 := by ring
  have hlow := hm (show j^2 ≤ j^2+1+i by omega)
  have hupp := hm (show j^2+1+i ≤ (j+1)^2 by omega)
  refine ⟨by omega,by omega,?_⟩
  have hstart : k^2+(j^2+1+i) ≤ block k r (j^2+1+i) := by
    have := wait_split _ (block_inc k r) (j^2+1+i)
    rw [show block k r 0 = r^2 by rfl] at this
    omega
  have hc := (block_step k r (j^2+i)).2
  have he : k^2+j^2+1+i+D (j^2+1+i) = block k r (j^2+1+i) := by
    dsimp [D]
    omega
  rw [he,show j^2+1+i = j^2+i+1 by omega,hc]
  congr 1
  omega

/-- Four successive markers cannot keep the same small nonzero shift.
    Only the marker endpoints are assumed, with no probabilistic model. -/
theorem no_four_markers {k r j t q : ℕ} (hr : k ≤ r) (ht : 0 < t)
    (hw : 6*t < 4^q) (hl : (6*q+2)*4^q < 2*j)
    (h : ∀ i ≤ 3, block k r ((j+i)^2) = r^2+(j+i+t)^2) : False := by
  obtain ⟨a,ha,ha',hda⟩ := marker_multiple hr (by omega : 2*t < 4^q) hl
    (h 0 (by decide)) (h 1 (by decide))
  obtain ⟨b,hb,hb',hdb⟩ := marker_multiple (j := j+2) hr (by omega : 2*t < 4^q)
    (by omega) (h 2 (by decide)) (h 3 (by decide))
  rw [delta_add] at hb hb'
  have hdiv := Nat.dvd_sub hdb hda
  have := Nat.le_of_dvd (by omega : 0 < b-a) hdiv
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

/-- Cost bound on traversing each open interval between successive
    square offsets. The interval starting at offset zero is empty. -/
def shortStretches (k r J T : ℕ) : Prop :=
  ∀ j < J, block k r (j^2+2*j) ≤ block k r (j^2) + 2*j + 2*T

theorem marker_envelope {k r J T : ℕ} (h : shortStretches k r J T)
    (hk : J^2 ≤ 2*k) (hr : (J+T)^2 ≤ 2*r) {j : ℕ} (hj : j ≤ J) :
    block k r (j^2) ≤ r^2+(j+T)^2 := by
  induction j with
  | zero =>
    rw [show (0:ℕ)^2 = 0 by decide,show block k r 0 = r^2 by rfl]
    exact Nat.le_add_right _ _
  | succ j ih =>
    have h₁ := ih (by omega)
    have h₂ := h j hj
    have hup : block k r (j^2+2*j) < r^2+(j+1+T)^2 := by
      rw [show (j+1+T)^2 = (j+T)^2+2*j+2*T+1 by ring]
      omega
    have hreq := marked (r := k) (x := j+1) (by omega)
      ((Nat.pow_le_pow_left hj 2).trans hk)
    have hcan := marked (r := r) (x := j+1+T) (by omega)
      ((Nat.pow_le_pow_left (show j+1+T ≤ J+T by omega) 2).trans hr)
    rw [show (j+1)^2 = j^2+2*j+1 by ring] at hreq ⊢
    rw [← Nat.add_assoc] at hreq
    exact read_min (a := k^2) (b := r^2) hup (hcan.trans hreq.symm)

theorem marker_wait_bound {k r J T : ℕ} (h : shortStretches k r J T)
    (hk : J^2 ≤ 2*k) (hr : (J+T)^2 ≤ 2*r) :
    waitTwo (block k r) (J^2) + waitOther (block k r) (J^2) ≤ 2*J*T+T^2 := by
  have he := marker_envelope h hk hr le_rfl
  have hw := wait_split _ (block_inc k r) (J^2)
  rw [show block k r 0 = r^2 by rfl] at hw
  rw [show (J+T)^2 = J^2+2*J*T+T^2 by ring] at he
  omega

theorem prefix_marker_bound {m k J T : ℕ} (hm : 0 < m) (hp : 0 < k)
    (h : shortStretches k (rootAt m k) J T) (hu : (J+T)^2 ≤ 2*k) :
    prefixTwo m (k^2+J^2) ≤ prefixTwo m (k^2) + 2*J*T+T^2 := by
  have low : k ≤ rootAt m k := by have := root_lower m k hm hp; omega
  have hb := marker_wait_bound h ((Nat.pow_le_pow_left
    (show J ≤ J+T by omega) 2).trans hu) (by omega)
  rw [split_steps hm hp]
  omega

/-- A discrepancy between two genuine label-2 times. -/
theorem marker_drop {m k J T : ℕ} (hm : 0 < m) (hp : 0 < k) (hj : 0 < J)
    (h : shortStretches k (rootAt m k) J T) (hu : (J+T)^2 ≤ 2*k) :
    c (k^2+1) = 2 ∧ c (k^2+J^2) = 2 ∧
    prefixTwo m (k^2+J^2) + (k^2+1) + J^2 ≤
      prefixTwo m (k^2+1) + (k^2+J^2) + (1+2*J*T+T^2) := by
  have h₁ := marked (r := k) (x := 1) (by decide) (by norm_num; omega)
  have h₂ := marked (r := k) hj ((Nat.pow_le_pow_left
    (show J ≤ J+T by omega) 2).trans hu)
  have hb := prefix_marker_bound hm hp h hu
  have he := split_steps hm hp 1
  exact ⟨by simpa using h₁,h₂,by omega⟩

/-- At most one of two distant endpoints can be near its own index. -/
theorem marker_excludes_pair {m k J T B : ℕ} (hm : 0 < m) (hp : 0 < k)
    (h : shortStretches k (rootAt m k) J T) (hu : (J+T)^2 ≤ 2*k)
    (he : 1+2*J*T+T^2+2*B < J^2) :
    prefixTwo m (k^2+1) > k^2+1+B ∨ prefixTwo m (k^2+J^2)+B < k^2+J^2 := by
  have hj : 0 < J := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he)
  have hh := (marker_drop hm hp hj h hu).2.2
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

/-- If a label-2 match lands on a square offset, that offset is
    at least the input offset. The excess in the square roots
    is nondecreasing over any list of successive markers. -/
theorem shift_step {k r j a b : ℕ}
    (hx : block k r (j^2) = r^2+(j+a)^2)
    (hy : block k r ((j+1)^2) = r^2+(j+1+b)^2) : a ≤ b := by
  have hh := block_inc k r (show j^2 < (j+1)^2 by rw [show (j+1)^2 = j^2+2*j+1 by ring]; omega)
  rw [hx,hy] at hh
  by_contra! he
  have := Nat.pow_le_pow_left (show j+1+b ≤ j+a by omega) 2
  omega

theorem shift_grows {k r j q : ℕ} {t : ℕ → ℕ}
    (hr : k ≤ r) (ht : 0 < t j) (hw : 6*t j < 4^q)
    (hl : (6*q+2)*4^q < 2*j)
    (h : ∀ i, j ≤ i → i ≤ j+3 → block k r (i^2) = r^2+(i+t i)^2) :
    ∃ i, j ≤ i ∧ i < j+3 ∧ t i < t (i+1) := by
  by_contra! he
  have same (u : ℕ) (hu : u ≤ 3) : t (j+u) = t j := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have hm := shift_step (h (j+u) (by omega) (by omega))
        (h (j+u+1) (by omega) (by omega))
      have hle := he (j+u) (by omega) (by omega)
      rw [← Nat.add_assoc]
      exact (le_antisymm hle hm).trans (ih (by omega))
  apply no_four_markers hr ht hw hl
  intro u hu
  rw [h (j+u) (by omega) (by omega), same u hu]

/-- The skipped length when an extra target marker is passed.
    No assumption about the other labels of the target is needed. -/
theorem big_gap {k r j a b E : ℕ}
    (hx : block k r (j^2) = r^2+(j+a)^2)
    (hy : block k r ((j+1)^2) = r^2+(j+1+b)^2)
    (ht : a < b)
    (hs : block k r (j^2+2*j) ≤ block k r (j^2)+2*j+E) :
    2*j+4*a+3 ≤ gap (block k r) (j^2+2*j) + E := by
  have hu := Nat.pow_le_pow_left (show j+a+2 ≤ j+1+b by omega) 2
  rw [show (j+1)^2 = j^2+2*j+1 by ring] at hy
  rw [show (j+a+2)^2 = (j+a)^2+4*j+4*a+4 by ring] at hu
  unfold gap
  omega

theorem big_wait {k r j q E : ℕ} {t : ℕ → ℕ}
    (hr : k ≤ r) (ht : 0 < t j) (hw : 6*t j < 4^q)
    (hl : (6*q+2)*4^q < 2*j) (hk : (j+3)^2 ≤ 2*k)
    (h : ∀ i, j ≤ i → i ≤ j+3 → block k r (i^2) = r^2+(i+t i)^2)
    (hs : ∀ i, j ≤ i → i < j+3 →
      block k r (i^2+2*i) ≤ block k r (i^2)+2*i+E) :
    ∃ i, j ≤ i ∧ i < j+3 ∧
      waitTwo (block k r) (i^2+2*i) + (2*i+4*t i+3) ≤
        waitTwo (block k r) ((i+1)^2) + E := by
  obtain ⟨i,hi,hi',hstep⟩ := shift_grows hr ht hw hl h
  have hg := big_gap (h i hi (by omega)) (h (i+1) (by omega) (by omega))
    hstep (hs i hi hi')
  have hc := marked (r := k) (x := i+1) (by omega)
    ((Nat.pow_le_pow_left (show i+1 ≤ j+3 by omega) 2).trans hk)
  refine ⟨i,hi,hi',?_⟩
  rw [show (i+1)^2 = i^2+2*i+1 by ring] at hc ⊢
  rw [← Nat.add_assoc] at hc
  rw [waitTwo,(block_step k r _).2,if_pos hc]
  omega

/-- Existence of actual marker indices on a sparse output prefix. -/
theorem marker_positions {k r J T : ℕ}
    (h : shortStretches k r J T) (hk : J^2 ≤ 2*k) (hr : (J+T)^2 ≤ 2*r)
    (hs : ∀ u, 0 < u → u ≤ (J+T)^2 → c (r^2+u) = 2 → ∃ z : ℕ, z^2 = u) :
    ∃ t : ℕ → ℕ, ∀ j ≤ J, t j ≤ T ∧ block k r (j^2) = r^2+(j+t j)^2 := by
  have aux (j : ℕ) : ∃ a, j ≤ J → a ≤ T ∧ block k r (j^2) = r^2+(j+a)^2 := by
    by_cases hj : j ≤ J
    · by_cases hj' : j = 0
      · exact ⟨0,fun _ => ⟨by omega, by subst j; simp [block,readFrom]⟩⟩
      have hp : 0 < j^2 := by positivity
      have hl := wait_split _ (block_inc k r) (j^2)
      rw [show block k r 0 = r^2 by rfl] at hl
      have hu := marker_envelope h hk hr hj
      have hc : c (block k r (j^2)) = 2 := by
        have hstep := (block_step k r (j^2-1)).2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j^2),
          show k^2+(j^2-1)+1 = k^2+j^2 by omega] at hstep
        exact hstep.trans (marked (by omega) ((Nat.pow_le_pow_left hj 2).trans hk))
      have hu' := Nat.pow_le_pow_left (show j+T ≤ J+T by omega) 2
      have he : r^2+(block k r (j^2)-r^2) = block k r (j^2) := by omega
      obtain ⟨z,hz⟩ := hs (block k r (j^2)-r^2) (by omega) (by omega) (by rwa [he])
      have hlo : j ≤ z := unsquare (by omega)
      have hhi : z ≤ j+T := unsquare (by omega)
      refine ⟨z-j,fun _ => ⟨by omega,?_⟩⟩
      rw [Nat.add_sub_of_le hlo,hz,he]
    · exact ⟨0,fun hx => (hj hx).elim⟩
  choose t ht using aux
  exact ⟨t,ht⟩

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section

lemma square_parity {r s : ℕ} (h : r^2 % 128 = s^2 % 128) : r % 2 = s % 2 := by
  have p (x : ℕ) : x^2 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with ht|ht <;> rw [ht]
  have := p r
  have := p s
  omega

/-- Two short advances with the same parity must coincide if the two
    interior spans differ by at most k and the starting roots are close. -/
lemma lock_step {k r g a b x y : ℕ} (hr : k ≤ r) (hg : 2*g ≤ k)
    (ha : 0 < a) (ha' : a ≤ 3) (hb : 0 < b)
    (hmod : a % 2 = b % 2)
    (hx : (r+a-1)^2 ≤ r^2+x) (hx' : r^2+x < (r+a)^2)
    (hy : (r+g+b-1)^2 ≤ (r+g)^2+y) (hy' : (r+g)^2+y < (r+g+b)^2)
    (hxy : x ≤ y+k) (hyx : y ≤ x+k) : a = b := by
  by_contra he
  by_cases h : a < b
  · have hm := Nat.pow_le_pow_left (show r+g+(a+1) ≤ r+g+b-1 by omega) 2
    nlinarith only [hr,hm,hy,hx',hyx, Nat.zero_le r, Nat.zero_le a,
      Nat.zero_le g, Nat.zero_le (g*a)]
  · have ha3 : a = 3 := by omega
    have hb1 : b = 1 := by omega
    rw [ha3,show r+3-1 = r+2 by omega] at hx
    rw [hb1] at hy'
    nlinarith only [hr,hg,hx,hy',hxy]

/-- With matching square residues in two consecutive blocks, any common
    advance of 1, 2 or 3 requires the root gap to be a multiple of 32. -/
lemma lock_mod {r g a : ℕ} (ha : 0 < a) (ha' : a ≤ 3)
    (h : r^2 % 128 = (r+g)^2 % 128)
    (h' : (r+a)^2 % 128 = (r+g+a)^2 % 128) : 32 ∣ g := by
  rw [show (r+a)^2 = r^2 + (2*r*a+a^2) by ring,
      show (r+g+a)^2 = (r+g)^2 + (2*r*a+a^2)+2*a*g by ring] at h'
  interval_cases a <;> norm_num at h' <;> omega

lemma whole_span {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (rootAt m (k+1)-1)^2 ≤ (rootAt m k)^2+(2*k+interiorCost m k) ∧
    (rootAt m k)^2+(2*k+interiorCost m k) < (rootAt m (k+1))^2 := by
  have hx := wait_split _ (block_inc k (rootAt m k)) (2*k)
  rw [show block k (rootAt m k) 0 = (rootAt m k)^2 by rfl] at hx
  have he : block k (rootAt m k) (2*k) = (rootAt m k)^2+(2*k+interiorCost m k) := by
    unfold interiorCost
    omega
  rw [← he]
  refine ⟨previous_square hm hk,?_⟩
  rw [read_walk hm hk,root_sq hm (by omega : 0 < k+1)]
  apply seq_strictMono
  have hp : 0 < k^2 := by positivity
  rw [show (k+1)^2 = k^2+2*k+1 by ring]
  omega

theorem small_gap_discrepancy {m k : ℕ} (hm : 0 < m) (hk : 62 ≤ k)
    (hlo : rootAt 2 k < rootAt m k) (hhi : rootAt m k < rootAt 2 k+32)
    (ha : rootAt 2 (k+1) ≤ rootAt 2 k+3)
    (h : (rootAt 2 k)^2 % 128 = (rootAt m k)^2 % 128)
    (h' : (rootAt 2 (k+1))^2 % 128 = (rootAt m (k+1))^2 % 128)
    (vx : waitOther (block k (rootAt 2 k)) (2*k) ≤ k)
    (vy : waitOther (block k (rootAt m k)) (2*k) ≤ k) :
    waitTwo (block k (rootAt 2 k)) (2*k) ≠
      waitTwo (block k (rootAt m k)) (2*k) := by
  intro he
  have hp : 0 < k := by omega
  have hr : k ≤ rootAt 2 k := by have := root_lower 2 k (by decide) hp; omega
  have hs (u : ℕ) (hu : 0 < u) : rootAt u k < rootAt u (k+1) := by
    rw [← step_walk hu hp]
    exact step_strict hp _
  have h₁ := hs 2 (by decide)
  have h₂ := hs m hm
  obtain ⟨hx,hx'⟩ := whole_span (by decide : 0 < 2) hp
  obtain ⟨hy,hy'⟩ := whole_span hm hp
  have hh := square_parity h
  have hh' := square_parity h'
  generalize rootAt 2 k = r, rootAt m k = s, rootAt 2 (k+1) = u,
    rootAt m (k+1) = v at hlo hhi ha h h' hr h₁ h₂ hx hx' hy hy' hh hh'
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h₁.le
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h₂.le
  have hab : a = b := lock_step hr (by omega : 2*g ≤ k) (by omega) (by omega)
    (by omega) (by omega) hx hx' hy hy' (by unfold interiorCost; omega)
    (by unfold interiorCost; omega)
  subst b
  have := lock_mod (a := a) (by omega) (by omega) h h'
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

def rootGap (m b k : ℕ) := rootAt m k - rootAt b k
def costTwo (m k : ℕ) := waitTwo (block k (rootAt m k)) (2*k)
def costRest (m k : ℕ) := waitOther (block k (rootAt m k)) (2*k)
def excessTwo (m b k : ℕ) := costTwo m k - costTwo b k

lemma roots_order {m b k : ℕ} (hb : 0 < b) (h : b ≤ m) (hk : 0 < k) :
    rootAt b k ≤ rootAt m k := by
  apply unsquare
  rw [root_sq hb hk,root_sq (hb.trans_le h) hk]
  exact seq_seed_mono _ (Nat.pow_le_pow_left h 2)

lemma roots_advance {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    rootAt m k < rootAt m (k+1) := by
  rw [← step_walk hm hk]
  exact step_strict hk _

/-- If the larger starting root gains l+1 more than the smaller,
the extra span pays the increase in squared gap and a further 2*r*l. -/
lemma span_growth {r g a l x y : ℕ} (ha : 0 < a)
    (hx : r^2+x < (r+a)^2)
    (hy : (r+g+(a+(l+1))-1)^2 ≤ (r+g)^2+y) :
    x + (g+(l+1))^2 + 2*r*l ≤ y + g^2 := by
  rw [show r+g+(a+(l+1))-1 = r+g+a+l by omega] at hy
  nlinarith only [hx,hy,Nat.mul_le_mul_right g ha,Nat.mul_le_mul_right l ha]

theorem growth_cost {m b k : ℕ} (hb : 0 < b) (h : b ≤ m) (hk : 0 < k)
    (hu : rootGap m b k < rootGap m b (k+1)) :
    interiorCost b k + rootGap m b (k+1)^2 +
      2*rootAt b k*(rootGap m b (k+1)-rootGap m b k-1) ≤
      interiorCost m k + rootGap m b k^2 := by
  have hm := hb.trans_le h
  have hor := roots_order hb h hk
  have hor' := roots_order hb h (by omega : 0 < k+1)
  have hr := roots_advance hb hk
  have hx := (whole_span hb hk).2
  have hy := (whole_span hm hk).1
  unfold rootGap at hu ⊢
  generalize rootAt b k = r, rootAt m k = s, rootAt b (k+1) = u,
    rootAt m (k+1) = v at hor hor' hr hx hy hu ⊢
  let g := s-r
  let a := u-r
  let l := v-u-(s-r)-1
  have he : v-u = g+(l+1) := by dsimp [g,l]; omega
  have h₁ : r^2+(2*k+interiorCost b k) < (r+a)^2 := by
    rwa [show r+a=u by dsimp [a]; omega]
  have h₂ : (r+g+(a+(l+1))-1)^2 ≤ (r+g)^2+(2*k+interiorCost m k) := by
    rwa [show r+g+(a+(l+1))=v by dsimp [a,g,l]; omega,
         show r+g=s by dsimp [g]; omega]
  have hp := span_growth (by dsimp [a]; omega : 0 < a) h₁ h₂
  change interiorCost b k + (v-u)^2 + 2*r*l ≤ interiorCost m k + g^2
  rw [he]
  omega

theorem growth_two {m b k : ℕ} (hb : 0 < b) (h : b ≤ m) (hk : 0 < k) :
    (rootGap m b (k+1)^2 - rootGap m b k^2) +
      2*rootAt b k*(rootGap m b (k+1)-rootGap m b k-1) ≤
      excessTwo m b k + costRest m k := by
  by_cases hu : rootGap m b k < rootGap m b (k+1)
  · have ht := growth_cost hb h hk hu
    have := Nat.pow_le_pow_left hu.le 2
    unfold interiorCost at ht
    unfold excessTwo costTwo costRest
    omega
  · have := Nat.pow_le_pow_left (le_of_not_gt hu) 2
    rw [Nat.sub_eq_zero_of_le this, Nat.sub_eq_zero_of_le (le_of_not_gt hu)]
    simp

/-- For small block excesses the root gap can grow by at most one,
and the new gap cannot exceed half the local budget rounded up. -/
theorem growth_cap {m b k : ℕ} (hb : 0 < b) (h : b ≤ m) (hk : 0 < k)
    (hu : rootGap m b k < rootGap m b (k+1)) :
    2*rootGap m b (k+1) ≤ excessTwo m b k + costRest m k + 1 := by
  have ht := growth_two hb h hk
  have hs := Nat.pow_le_pow_left (show rootGap m b k + 1 ≤ rootGap m b (k+1) from hu) 2
  have hq : rootGap m b k^2 + 2*rootGap m b (k+1) ≤ rootGap m b (k+1)^2+1 := by
    have := Nat.pow_le_pow_left
      (show rootGap m b k ≤ rootGap m b (k+1)-1 by omega) 2
    have he : rootGap m b (k+1)-1+1 = rootGap m b (k+1) := by omega
    nlinarith only [this,congrArg (fun t : ℕ => t^2) he, he]
  omega

theorem prefix_growth {m b : ℕ} (hb : 0 < b) (h : b ≤ m) (K : ℕ) :
    rootGap m b (K+1)^2 +
      (∑ j ∈ range K, 2*rootAt b (j+1)*(rootGap m b (j+1+1)-rootGap m b (j+1)-1)) ≤
      (m-b)^2 + (∑ j ∈ range K, excessTwo m b (j+1)) + otherTotal m K := by
  induction K with
  | zero => simp [rootGap,rootAt,seq,pow_two,otherTotal]
  | succ K ih =>
    have ht := growth_two hb h (by omega : 0 < K+1)
    unfold costRest at ht
    unfold otherTotal at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    omega

theorem max_growth {m b L : ℕ} (hb : 0 < b) (h : b ≤ m) (K : ℕ)
    (hL : ∀ k, 0 < k → k ≤ K → excessTwo m b k + costRest m k ≤ L) :
    2*rootGap m b (K+1) ≤ max (2*(m-b)) (L+1) := by
  induction K with
  | zero => simp [rootGap,rootAt,seq,pow_two]
  | succ K ih =>
    have hi := ih (fun k h₁ h₂ => hL k h₁ (by omega))
    by_cases hu : rootGap m b (K+1) < rootGap m b (K+1+1)
    · have := growth_cap hb h (by omega : 0 < K+1) hu
      have := hL (K+1) (by omega) le_rfl
      omega
    · omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

def deficit (m k : ℕ) := 2*k - costTwo m k
def surplus (m k : ℕ) := costTwo m k - 2*k
def shortfall (m k : ℕ) := 2*k - rootAt m k
def overrun (m k : ℕ) := rootAt m k - 2*k

/-- A step that increases the deficit of the root below 2k must be a
unit step. In this case even the entire interior cost is at most 2(r-k). -/
theorem short_step {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : shortfall m k < shortfall m (k+1)) :
    shortfall m (k+1) = shortfall m k + 1 ∧
    2*shortfall m k + costRest m k ≤ deficit m k := by
  have hr := roots_advance hm hk
  have he : rootAt m (k+1) = rootAt m k+1 := by unfold shortfall at h; omega
  have hh := (whole_span hm hk).2
  rw [he,show (rootAt m k+1)^2 = rootAt m k^2+2*rootAt m k+1 by ring] at hh
  unfold interiorCost at hh
  unfold shortfall at h ⊢
  unfold deficit costTwo costRest
  omega

theorem short_charge {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    shortfall m (k+1)^2 ≤ shortfall m k^2 + deficit m k + 1 := by
  by_cases h : shortfall m k < shortfall m (k+1)
  · obtain ⟨he,hl⟩ := short_step hm hk h
    rw [he]
    nlinarith only [show 2*shortfall m k ≤ deficit m k by omega]
  · have := Nat.pow_le_pow_left (le_of_not_gt h) 2
    omega

/-- Stronger than a squared deviation estimate. The first unit of
growth above the line already costs at least 4k. -/
theorem over_charge {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (overrun m (k+1)^2 - overrun m k^2) +
      4*k*(overrun m (k+1)-overrun m k) ≤ surplus m k + costRest m k := by
  by_cases h : overrun m k < overrun m (k+1)
  · let g := overrun m k
    let l := overrun m (k+1)-g-1
    have he : overrun m (k+1) = g+(l+1) := by dsimp [g,l]; omega
    have hr : rootAt m k ≤ 2*k+g := by unfold g overrun; omega
    have hs : 2*k+g+(2+(l+1)) = rootAt m (k+1) := by
      unfold overrun at he h
      omega
    have hx : (2*k)^2+8*k < (2*k+2)^2 := by nlinarith
    have hy : (2*k+g+(2+(l+1))-1)^2 ≤ (2*k+g)^2+(2*k+interiorCost m k) := by
      rw [hs]
      exact (whole_span hm hk).1.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hr 2) _)
    have ht := span_growth (by decide : 0 < 2) hx hy
    rw [← he,show 2*(2*k)*l = 4*k*l by ring] at ht
    have hz : 4*k*(overrun m (k+1)-overrun m k) = 4*k*l+4*k := by
      rw [show overrun m (k+1)-overrun m k = l+1 by dsimp [l,g]; omega]
      ring
    rw [hz]
    have := Nat.pow_le_pow_left h.le 2
    unfold interiorCost at ht
    unfold g at ht
    unfold surplus costTwo costRest
    omega
  · have := Nat.pow_le_pow_left (le_of_not_gt h) 2
    rw [Nat.sub_eq_zero_of_le this,Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    simp

theorem prefix_short {m : ℕ} (hm : 0 < m) (K : ℕ) :
    shortfall m (K+1)^2 ≤ (2-m)^2 + (∑ j ∈ range K, deficit m (j+1)) + K := by
  induction K with
  | zero => simp [shortfall,rootAt,seq,pow_two]
  | succ K ih =>
    have := short_charge hm (by omega : 0 < K+1)
    rw [sum_range_succ]
    omega

theorem prefix_over {m : ℕ} (hm : 0 < m) (K : ℕ) :
    overrun m (K+1)^2 +
      (∑ j ∈ range K, 4*(j+1)*(overrun m (j+1+1)-overrun m (j+1))) ≤
      (m-2)^2 + (∑ j ∈ range K, surplus m (j+1)) + otherTotal m K := by
  induction K with
  | zero => simp [overrun,rootAt,seq,pow_two,otherTotal]
  | succ K ih =>
    have ht := over_charge hm (by omega : 0 < K+1)
    unfold costRest at ht
    unfold otherTotal at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    omega

theorem two_balance {m : ℕ} (hm : 0 < m) (K : ℕ) :
    prefixTwo m ((K+1)^2) + (∑ j ∈ range K, deficit m (j+1)) =
      K*(K+1) + (∑ j ∈ range K, surplus m (j+1)) := by
  induction K with
  | zero => simp [prefixTwo,waitTwo]
  | succ K ih =>
    rw [split_block hm (by omega : 0 < K+1),sum_range_succ,sum_range_succ,
        show (K+1)*(K+1+1) = K*(K+1)+2*(K+1) by ring]
    unfold deficit surplus costTwo at ih ⊢
    omega

/-- The positive variation of the difference at square indices is
controlled by deviations on opposite sides of the common reference 2k. -/
theorem variation_bound (m b K : ℕ) :
    (∑ j ∈ range K, excessTwo m b (j+1)) ≤
      (∑ j ∈ range K, surplus m (j+1)) + (∑ j ∈ range K, deficit b (j+1)) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold excessTwo surplus deficit
  omega

end
end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits

/-- The two possible marker jumps are distinguishable by the skip count. -/
lemma distinguish_jump {j t u e f a b w v B : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) (ht : 4*t ≤ j) (hu : 4*u ≤ j)
    (he : e ≤ j) (hf : f ≤ j) (hB : 2*B ≤ j)
    (hw : w+e = 2*t+(2*j+2*t+3)*a)
    (hv : v+f = 2*u+(2*j+2*u+3)*b)
    (hwv : w ≤ v+B) (hvw : v ≤ w+B) : a = b := by
  interval_cases a <;> interval_cases b <;> simp only [mul_zero,mul_one] at hw hv <;> omega

/-- One exceptional binary match can instead be detected on a pair
of intervals with no jump. All quantities here are integer counts. -/
lemma wait_separation {t u e f w v A B : ℕ} (hw : w+e = 2*t) (hv : v+f = 2*u)
    (he : e+A ≤ 2*t) (hf : 2*u ≤ f+B) : v+A ≤ w+B := by
  omega

/-- Three integer approximations to values with small second
difference have zero second difference. -/
lemma progression_rounding {Q a b c x y z E : ℤ}
    (hx : -E ≤ x-Q*a ∧ x-Q*a ≤ E)
    (hy : -E ≤ y-Q*b ∧ y-Q*b ≤ E)
    (hz : -E ≤ z-Q*c ∧ z-Q*c ≤ E)
    (hd : -E ≤ x-2*y+z ∧ x-2*y+z ≤ E) (hQ : 5*E < Q) :
    a+c = 2*b := by
  have h : -Q < Q*(a+c-2*b) ∧ Q*(a+c-2*b) < Q := by
    rw [show Q*(a+c-2*b) = Q*a+Q*c-2*(Q*b) by ring]
    omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · have := mul_le_mul_of_nonneg_left (show a+c-2*b ≤ -1 by omega) (show 0 ≤ Q by omega)
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ a+c-2*b by omega) (show 0 ≤ Q by omega)
    omega

/-- A centered small residue cannot change at the next scale. -/
lemma nested_residues {X P i j e f : ℤ} (he : X = P*i+e) (hf : X = 4*P*j+f)
    (hlo : -P < f-e) (hhi : f-e < P) : e = f := by
  have h : f-e = P*(i-4*j) := by linear_combination he - hf
  by_cases hu : i = 4*j
  · rw [hu,sub_self,mul_zero] at h
    omega
  rcases lt_or_gt_of_ne hu with hl|hl
  · have := mul_le_mul_of_nonneg_left (show i-4*j ≤ -1 by omega) (show 0 ≤ P by omega)
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ i-4*j by omega) (show 0 ≤ P by omega)
    omega

lemma adjacent_residues {P r s a b e f : ℤ}
    (h : P ∣ s^2-r^2-e) (h' : P ∣ (s+b)^2-(r+a)^2-f) :
    P ∣ 2*b*s - (2*a*r+(f-e+a^2-b^2)) := by
  rw [show 2*b*s-(2*a*r+(f-e+a^2-b^2)) =
    ((s+b)^2-(r+a)^2-f) - (s^2-r^2-e) by ring]
  exact dvd_sub h' h

/-- Eliminate the larger root between two consecutive congruences. -/
lemma quadratic_obstruction {P r s a b e c : ℤ}
    (h : P ∣ s^2-r^2-e) (hl : P ∣ 2*b*s-(2*a*r+c)) :
    P ∣ 4*(a^2-b^2)*r^2+4*a*c*r+c^2-4*b^2*e := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := hl
  refine ⟨4*b^2*u-(2*b*s+(2*a*r+c))*v,?_⟩
  linear_combination 4*b^2*hu - (2*b*s+(2*a*r+c))*hv

lemma equal_advance_lock {P r s a e : ℤ}
    (h : P ∣ s^2-r^2-e) (h' : P ∣ (s+a)^2-(r+a)^2-e) :
    P ∣ 2*a*(s-r) := by
  rw [show 2*a*(s-r) = 2*a*s-(2*a*r+(e-e+a^2-a^2)) by ring]
  exact adjacent_residues h h'

/-- The difference of cumulative costs at the two ends of a step. -/
lemma discrepancy_at_step {m b n t B : ℕ} (hn : 0 < n) (hc : c (n+1) = 2)
    (hx : prefixTwo m n + t ≤ prefixTwo b n + B)
    (hy : prefixTwo b (n+1) + B ≤ prefixTwo m (n+1) + t) :
    gap (seq (b^2)) (n-1) ≤ gap (seq (m^2)) (n-1) := by
  rw [wait_diff_step m n hn,wait_diff_step b n hn,if_pos hc,if_pos hc] at hy
  omega

theorem discrepancy_cap {m b n B : ℕ} (hn : 0 < n) (hc : c (n+1) = 2)
    (hx : prefixTwo b n ≤ prefixTwo m n + B)
    (hy : prefixTwo m (n+1) ≤ prefixTwo b (n+1) + B) :
    gap (seq (m^2)) (n-1) ≤ gap (seq (b^2)) (n-1)+2*B := by
  rw [wait_diff_step m n hn,wait_diff_step b n hn,if_pos hc,if_pos hc] at hy
  omega

end OMA.S_oeis_a159629.Waits

namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

lemma prefix_increasing (m : ℕ) : Monotone (prefixTwo m) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : 0 < i
  · rw [wait_diff_step m i hi]
    exact Nat.le_add_right _ _
  · simp [show i = 0 by omega,prefixTwo]

theorem comparison_all {m b k n : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hk : 0 < k) (h₁ : k^2 ≤ n) (h₂ : n ≤ (k+1)^2) :
    prefixTwo m n ≤ prefixTwo b n + 2*k +
      (∑ j ∈ range k, surplus m (j+1)) + (∑ j ∈ range k, deficit b (j+1)) := by
  have hu := two_balance hm k
  have hl := two_balance hb k
  have h₃ := prefix_increasing m h₂
  have h₄ := prefix_increasing b h₁
  rw [split_block hb hk] at hl
  have hv : prefixTwo b (k^2) + 2*k + (∑ j ∈ range k, surplus b (j+1)) ≥
      prefixTwo b (k^2) + waitTwo (block k (rootAt b k)) (2*k) := by
    have h₆ : surplus b k ≤ (∑ j ∈ range k, surplus b (j+1)) := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [sum_range_succ]
      exact Nat.le_add_left _ _
    change prefixTwo b (k^2) + 2*k + _ ≥ prefixTwo b (k^2) + costTwo b k
    have he : costTwo b k ≤ 2*k + surplus b k := by unfold surplus; omega
    omega
  omega

theorem independent_steps {P r s a b u v c d : ℤ}
    (h : P ∣ 2*b*s-(2*a*r+c)) (h' : P ∣ 2*v*s-(2*u*r+d)) :
    P ∣ 2*(b*u-v*a)*r+(b*d-v*c) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  refine ⟨v*x-b*y,?_⟩
  linear_combination v*hx - b*hy

theorem proportional_steps {P r s a b u v c e f : ℤ}
    (hp : a*v = b*u) (h : P ∣ 2*b*s-(2*a*r+c))
    (h' : P ∣ 2*v*s-(2*u*r+(f-e+u^2-v^2))) :
    P ∣ a^2*(f-e)-a*u*c-(b^2-a^2)*u^2 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  refine ⟨a*u*x-a^2*y,?_⟩
  linear_combination a*u*hx - a^2*hy + (2*a*s+a*v+b*u)*hp

theorem exact_remainder {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ z : ℕ, z ≤ 2*(rootAt m (k+1)-1) ∧
      (rootAt m (k+1)-1)^2 + z =
        rootAt m k^2 + 2*k + costTwo m k + costRest m k := by
  obtain ⟨h₁,h₂⟩ := whole_span hm hk
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h₁
  have hp := roots_advance hm hk
  have he : rootAt m (k+1)^2 = (rootAt m (k+1)-1)^2+2*(rootAt m (k+1)-1)+1 := by
    calc
      _ = (rootAt m (k+1)-1+1)^2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ rootAt m (k+1))]
      _ = _ := by ring
  unfold interiorCost at hz h₂
  unfold costTwo costRest
  exact ⟨z,by omega,by omega⟩

end
end OMA.S_oeis_a159629.Waits

-- Ledger
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

def width (m k : ℕ) := 2*k + costTwo m k + costRest m k
def seen (m k : ℕ) := count (rootAt m k ^ 2) (width m k)
def unused (m k : ℕ) := seen m k - marks k

lemma count_rank (a h : ℕ) :
    count a h + rank (a+h) = rank a + h := by
  have := rank_bound a h
  have := rank_mono (Nat.le_add_right a h)
  unfold count
  omega

lemma mixed_le_other (a b n : ℕ) :
    mixed (readFrom a b) n ≤ waitOther (readFrom a b) n := by
  induction n with
  | zero => simp [mixed,waitOther]
  | succ n ih =>
    have hl := (read_step a b n).1
    have hr := rank_bound (readFrom a b n) (readFrom a b (n+1) - readFrom a b n)
    rw [Nat.add_sub_of_le hl.le] at hr
    rw [mixed,waitOther]
    unfold gap
    split <;> omega

theorem width_end (m k : ℕ) :
    rootAt m k ^ 2 + width m k = block k (rootAt m k) (2*k) := by
  have := wait_split _ (block_inc k (rootAt m k)) (2*k)
  rw [show block k (rootAt m k) 0 = rootAt m k ^ 2 by rfl] at this
  unfold width costTwo costRest
  omega

theorem seen_balance (m k : ℕ) :
    seen m k + mixed (block k (rootAt m k)) (2*k) = marks k + costRest m k := by
  have hn := count_rank (rootAt m k ^ 2) (width m k)
  rw [width_end] at hn
  have hr := rank_account (k^2) (rootAt m k ^ 2) (2*k)
  have hi := marks_spec k
  change count _ _ + rank _ = _ + (2*k + _ + _) at hn
  unfold seen width costTwo costRest block at *
  omega

theorem seen_split (m k : ℕ) : seen m k = marks k + unused m k := by
  have hm : mixed (block k (rootAt m k)) (2*k) ≤ costRest m k :=
    mixed_le_other _ _ _
  have := seen_balance m k
  unfold unused
  omega

theorem unused_split (m k : ℕ) :
    unused m k + mixed (block k (rootAt m k)) (2*k) = costRest m k := by
  have := seen_split m k
  have := seen_balance m k
  omega

/-- Error comparison with any real normalizing length, with the sign
of the non-two cost retained before taking absolute values. -/
theorem ledger_identity (m k : ℕ) (L : ℝ) :
    (costTwo m k : ℝ) - 2*k =
    L * ((unused m k : ℝ) - marks k) - costRest m k +
      ((width m k : ℝ) - L * seen m k) -
      2 * ((2:ℝ)*k - L * marks k) := by
  rw [seen_split]
  unfold width
  push_cast
  ring

theorem ledger_error (m k : ℕ) (L : ℝ) :
    |((costTwo m k : ℝ) - 2*k + costRest m k) -
      L * ((unused m k : ℝ) - marks k)| ≤
    |(width m k : ℝ) - L * seen m k| + 2 * |(2:ℝ)*k - L * marks k| := by
  rw [ledger_identity,show ∀ x v y z : ℝ, x - v + y - 2*z + v - x = y - 2*z
     from fun x v y z => by ring]
  simpa only [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] using
    abs_sub ((width m k : ℝ) - L * seen m k) (2 * ((2:ℝ)*k - L * marks k))

end
end OMA.S_oeis_a159629.Waits

-- Holes
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

/-- Cost charged to a label-2 landing y, measured up to the preceding
label-2 integer. Include zero as an artificial left boundary. -/
def beforeSet (y : ℕ) := insert 0 ((range y).filter (fun t => c t = 2))
def preceding (y : ℕ) := (beforeSet y).max' ⟨0, mem_insert_self _ _⟩
def space (y : ℕ) := y - preceding y

theorem bound_preceding {x y : ℕ} (h : ∀ t, x < t → t < y → c t ≠ 2) :
    preceding y ≤ x := by
  have ht : preceding y ∈ beforeSet y := max'_mem _ _
  rw [beforeSet,mem_insert,mem_filter,mem_range] at ht
  by_contra! hc
  rcases ht with he|⟨hl,hc'⟩
  · omega
  · exact h _ hc hl hc'

theorem landing_space {s i : ℕ} (hc : c (seq s (i+1)) = 2) :
    gap (seq s) i + 1 ≤ space (seq s (i+1)) := by
  obtain ⟨hl,he⟩ := seq_next_mem s i
  have hp : preceding (seq s (i+1)) ≤ seq s i := by
    apply bound_preceding
    intro t ht hu ht'
    exact (Nat.not_le_of_lt hu) (seq_next_min ht (ht'.trans (hc.symm.trans he)))
  unfold space gap
  omega

def chosen (s n : ℕ) := (range n).filter (fun i => c (seq s (i+1)) = 2)
def positions (Y : ℕ) := (range (Y+1)).filter (fun y => c y = 2)

theorem chosen_waits (s n : ℕ) :
    waitTwo (seq s) n = ∑ i ∈ chosen s n, gap (seq s) i := by
  unfold chosen
  rw [sum_filter]
  induction n with
  | zero => simp [waitTwo]
  | succ n ih => rw [waitTwo,sum_range_succ,ih]

/-- The endpoint injection controls every increasing nonnegative weight,
so the input requests need not be sampled independently. -/
theorem charge_chosen (s n : ℕ) (F : ℕ → ℝ) (hf : Monotone F) (hp : ∀ t, 0 ≤ F t) :
    (∑ i ∈ chosen s n, F (gap (seq s) i + 1)) ≤
      ∑ y ∈ positions (seq s n), F (space y) := by
  let f (i : ℕ) := seq s (i+1)
  have hi : Function.Injective f := by
    intro i j he
    have : i+1 = j+1 := (seq_strictMono s).injective he
    omega
  have hs : (chosen s n).image f ⊆ positions (seq s n) := by
    intro y hy
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hy
    obtain ⟨hr,ht⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((seq_strictMono s).monotone (show i+1 ≤ n from mem_range.mp hr))), ht⟩
  calc
    _ ≤ ∑ i ∈ chosen s n, F (space (f i)) := by
      apply sum_le_sum
      intro i hi'
      exact hf (landing_space (mem_filter.mp hi').2)
    _ = ∑ y ∈ (chosen s n).image f, F (space y) :=
      by rw [sum_image hi.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hp _)

theorem clip_cost (A w : ℕ) : w = min w A + (w - A) := by omega

theorem clipped_block (s n A : ℕ) :
    waitTwo (seq s) n = (∑ i ∈ chosen s n, min (gap (seq s) i) A) +
      ∑ i ∈ chosen s n, (gap (seq s) i - A) := by
  rw [chosen_waits,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => clip_cost _ _)

end
end OMA.S_oeis_a159629.Waits

-- Energy
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

def hits (k r i : ℕ) :=
  count (block k r i) (block k r (i+1) - block k r i)

/-- The current request contributes -1 if it asks for a 2, and otherwise
the number of skipped 2s. This has no dependence on future requests. -/
def signal (k r i : ℕ) : ℝ :=
  (hits k r i : ℝ) - 2 * (if c (k^2+i+1) = 2 then 1 else 0)

lemma hits_two {k r i : ℕ} (h : c (k^2+i+1) = 2) :
    hits k r i = 1 := by
  obtain ⟨hl,hc⟩ := block_step k r i
  have hr : rank (block k r (i+1)) = rank (block k r i) + gap (block k r) i :=
    rank_two (hc.trans h)
  have := count_rank (block k r i) (block k r (i+1) - block k r i)
  rw [Nat.add_sub_of_le hl.le] at this
  unfold hits
  unfold gap at hr
  omega

lemma signal_two {k r i : ℕ} (h : c (k^2+i+1) = 2) :
    signal k r i = -1 := by
  rw [signal,hits_two h,if_pos h]
  norm_num

lemma hits_other {k r i : ℕ} (hi : i < 2*k) (h : c (k^2+i+1) ≠ 2) :
    hits k r i ≤ 7 := by
  obtain ⟨hl,hc⟩ := block_step k r i
  have hu := other_step (r := r) hi h
  have hr : rank (block k r i) < rank (block k r (i+1)) := by
    generalize block k r (i+1) = y at hl hc ⊢
    cases y with
    | zero => omega
    | succ y =>
      rw [rank,if_neg (show c (y+1) ≠ 2 by omega)]
      exact Nat.lt_succ_of_le (rank_mono (Nat.le_of_lt_succ hl))
  have := count_rank (block k r i) (block k r (i+1) - block k r i)
  rw [Nat.add_sub_of_le hl.le] at this
  unfold hits
  omega

theorem signal_bound {k r i : ℕ} (hi : i < 2*k) :
    -1 ≤ signal k r i ∧ signal k r i ≤ 7 := by
  by_cases h : c (k^2+i+1) = 2
  · rw [signal_two h]
    norm_num
  · have hu : (hits k r i : ℝ) ≤ 7 := by exact_mod_cast hits_other hi h
    rw [signal,if_neg h]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (hits k r i)]

lemma sum_hits (k r n : ℕ) :
    (∑ i ∈ range n, hits k r i) + rank (block k r n) + r^2 =
      rank (r^2) + block k r n := by
  induction n with
  | zero => simp [show block k r 0 = r^2 by rfl,add_comm]
  | succ n ih =>
    have hl := (block_step k r n).1
    have ht := count_rank (block k r n) (block k r (n+1) - block k r n)
    rw [Nat.add_sub_of_le hl.le] at ht
    rw [sum_range_succ]
    unfold hits at ih ⊢
    omega

lemma sum_incoming (a n : ℕ) :
    (∑ i ∈ range n, if c (a+i+1) = 2 then 1 else 0) = count a n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [sum_range_succ,ih,count_next]

theorem signal_sum (m k : ℕ) :
    ∑ i ∈ range (2*k), signal k (rootAt m k) i = (unused m k : ℝ) - marks k := by
  have he : ∑ i ∈ range (2*k), hits k (rootAt m k) i = seen m k := by
    have hh := sum_hits k (rootAt m k) (2*k)
    rw [← width_end m k] at hh
    have := count_rank (rootAt m k ^ 2) (width m k)
    unfold seen
    omega
  have hm : (∑ i ∈ range (2*k), if c (k^2+i+1) = 2 then (1:ℝ) else 0) =
      (marks k : ℝ) := by
    have h : (∑ i ∈ range (2*k), if c (k^2+i+1) = 2 then 1 else 0) = marks k :=
      sum_incoming (k^2) (2*k)
    simpa using congrArg (Nat.cast : ℕ → ℝ) h
  unfold signal
  rw [sum_sub_distrib,← mul_sum,hm,← Nat.cast_sum,he,seen_split,Nat.cast_add]
  ring

def nearTerm (z : ℕ → ℝ) (n H : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if Nat.dist i j ≤ H then z i * z j else 0
def farTerm (z : ℕ → ℝ) (n H : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if H < Nat.dist i j then z i * z j else 0

theorem energy_split (z : ℕ → ℝ) (n H : ℕ) :
    (∑ i ∈ range n, z i)^2 = nearTerm z n H + farTerm z n H := by
  rw [sq,sum_mul]
  unfold nearTerm farTerm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt (Nat.dist i j) H with h|h
  · simp [h,not_lt.mpr h]
  · simp [h,not_le.mpr h]

theorem block_energy (m k H : ℕ) :
    ((unused m k : ℝ) - marks k)^2 =
    nearTerm (signal k (rootAt m k)) (2*k) H +
    farTerm (signal k (rootAt m k)) (2*k) H := by
  rw [← signal_sum]
  exact energy_split _ _ _

end
end OMA.S_oeis_a159629.Waits

-- Local
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

theorem signal_abs (k r i : ℕ) : |signal k r i| = hits k r i := by
  by_cases h : c (k^2+i+1) = 2
  · rw [signal_two h,hits_two h]
    norm_num
  · rw [signal,if_neg h,mul_zero,sub_zero,abs_of_nonneg (by positivity)]

theorem abs_total (m k : ℕ) :
    ∑ i ∈ range (2*k), |signal k (rootAt m k) i| = (seen m k : ℝ) := by
  simp only [signal_abs,← Nat.cast_sum]
  have hh := sum_hits k (rootAt m k) (2*k)
  rw [← width_end m k] at hh
  have := count_rank (rootAt m k ^ 2) (width m k)
  unfold seen
  congr 1
  omega

theorem near_bound (z : ℕ → ℝ) (n H : ℕ) (D : ℝ)
    (hd : ∀ i < n, (∑ j ∈ range n, if Nat.dist i j ≤ H then |z j| else 0) ≤ D) :
    |nearTerm z n H| ≤ (∑ i ∈ range n, |z i|) * D := by
  unfold nearTerm
  rw [sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd i (mem_range.mp hi)) (abs_nonneg (z i)))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  split <;> simp [abs_mul]

/-- Omitting all pairs with input lag at most H changes the square of
the signed count by at most the number seen times the local count. -/
theorem far_error (m k H : ℕ) (D : ℝ)
    (hd : ∀ i < 2*k, (∑ j ∈ range (2*k), if Nat.dist i j ≤ H then
        (hits k (rootAt m k) j : ℝ) else 0) ≤ D) :
    |((unused m k : ℝ) - marks k)^2 -
     farTerm (signal k (rootAt m k)) (2*k) H| ≤ (seen m k : ℝ)*D := by
  rw [block_energy m k H,add_sub_cancel_right,← abs_total m k]
  apply near_bound
  simpa only [signal_abs] using hd

theorem both_errors (m k : ℕ) (L : ℝ) :
    |(costTwo m k : ℝ) - 2*k| ≤
      |L * ((unused m k : ℝ) - marks k)| + costRest m k +
      (|(width m k : ℝ) - L * seen m k| + 2 * |(2:ℝ)*k - L * marks k|) := by
  have h := ledger_error m k L
  set x := (costTwo m k : ℝ) - 2*k
  set y := L * ((unused m k : ℝ) - marks k)
  have ht := abs_add_le (y - costRest m k) (x + costRest m k - y)
  rw [show y - costRest m k + (x + costRest m k - y) = x by ring] at ht
  have hu := abs_sub y (costRest m k : ℝ)
  rw [abs_of_nonneg (show (0:ℝ) ≤ (costRest m k : ℝ) from Nat.cast_nonneg _)] at hu
  exact ht.trans (add_le_add hu h)

theorem energy_cauchy (m H : ℕ) (I : Finset ℕ) :
    (∑ k ∈ I, |(unused m k : ℝ) - marks k|)^2 ≤
      (I.card : ℝ) *
      ∑ k ∈ I, (nearTerm (signal k (rootAt m k)) (2*k) H +
        farTerm (signal k (rootAt m k)) (2*k) H) := by
  simp_rw [← block_energy]
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
    (fun k => |(unused m k : ℝ) - marks k|)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] using h

end
end OMA.S_oeis_a159629.Waits

-- ClockEnergy
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

def forwardWindow (v : G → ℝ) (a : G) (r : ℕ) (x : G) :=
  ∑ t ∈ range r, v (x + t • a)

def lagProduct (v : G → ℝ) (a : G) (t : ℕ) :=
  ∑ x, v x * v (x + t • a)

def windowEnergy (v : G → ℝ) (a : G) (r : ℕ) :=
  ∑ x, forwardWindow v a r x ^ 2

theorem shift_total (v : G → ℝ) (b : G) :
    ∑ x, v (x + b) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.addRight b) v

theorem window_mass (v : G → ℝ) (a : G) (r : ℕ) :
    ∑ x, forwardWindow v a r x = (r:ℝ) * ∑ x, v x := by
  unfold forwardWindow
  rw [sum_comm]
  simp_rw [shift_total v]
  simp

theorem window_cauchy (v : G → ℝ) (a : G) (r : ℕ) :
    (r:ℝ)^2 * (∑ x, v x)^2 ≤ (Fintype.card G : ℝ) * windowEnergy v a r := by
  rw [← mul_pow,← window_mass v a r]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) (forwardWindow v a r)
  simpa only [windowEnergy,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] using h

omit [Fintype G] in theorem window_head (v : G → ℝ) (a : G) (r : ℕ) (x : G) :
    forwardWindow v a (r+1) x = v x + forwardWindow v a r (x+a) := by
  unfold forwardWindow
  rw [sum_range_succ']
  simp only [zero_smul,add_zero,add_smul,one_smul]
  rw [add_comm _ (v x)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_comm (i • a) a,add_assoc]

theorem energy_step (v : G → ℝ) (a : G) (r : ℕ) :
    windowEnergy v a (r+1) = windowEnergy v a r + lagProduct v a 0 +
      2 * ∑ t ∈ range r, lagProduct v a (t+1) := by
  have he : ∑ x, forwardWindow v a r (x+a)^2 = windowEnergy v a r :=
    shift_total (fun x => forwardWindow v a r x^2) a
  have hp : ∑ x, v x * forwardWindow v a r (x+a) =
      ∑ t ∈ range r, lagProduct v a (t+1) := by
    unfold forwardWindow lagProduct
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    rw [add_smul,one_smul,add_comm (i • a) a,add_assoc]
  rw [← he,← hp,mul_sum,lagProduct,← sum_add_distrib,← sum_add_distrib]
  unfold windowEnergy
  apply sum_congr rfl
  intro x _
  rw [window_head,zero_smul,add_zero]
  ring

theorem triangular_energy (v : G → ℝ) (a : G) (r : ℕ) :
    windowEnergy v a r = (r:ℝ) * lagProduct v a 0 +
      2 * ∑ u ∈ range r, ∑ t ∈ range u, lagProduct v a (t+1) := by
  induction r with
  | zero => simp [windowEnergy,forwardWindow]
  | succ r ih =>
    rw [energy_step,ih,sum_range_succ,Nat.cast_succ]
    ring

theorem cycle_absolute (d : G → ℝ) (a : G) (h : ℕ) :
    (h:ℝ) * |(∑ x, d x) - 2 * (Fintype.card G : ℝ)| ≤
      ∑ x, |forwardWindow d a h x - 2 * (h:ℝ)| := by
  have ht : (∑ x, (forwardWindow d a h x - 2 * (h:ℝ))) =
      (h:ℝ) * ((∑ x, d x) - 2 * (Fintype.card G : ℝ)) := by
    rw [sum_sub_distrib,window_mass,sum_const,card_univ,nsmul_eq_mul]
    ring
  apply le_trans _ (abs_sum_le_sum_abs _ _)
  rw [ht,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ h from Nat.cast_nonneg h)]

theorem actual_clock_bound (m k : ℕ) (v : G → ℝ) (a : G) (r : ℕ)
    (h : ∑ x, v x = (unused m k : ℝ) - marks k) :
    (r:ℝ)^2 * ((unused m k : ℝ) - marks k)^2 ≤ (Fintype.card G : ℝ) *
      ((r:ℝ) * lagProduct v a 0 +
         2 * ∑ u ∈ range r, ∑ t ∈ range u, lagProduct v a (t+1)) := by
  rw [← h,← triangular_energy]
  exact window_cauchy _ _ _

end
end OMA.S_oeis_a159629.Waits

-- Crossings
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

def excessAt (h r : ℕ) (d : ℝ) : ℝ :=
  if r < h then max (d - 2*(h:ℝ)) 0 else
    if r = h then |d - 2*(h:ℝ)| / 2 else max (2*(h:ℝ) - d) 0

/-- The triangular autocorrelation can be centered at the exact rank
threshold. The half-weight assigned to equality cancels the linear term. -/
theorem centered_triangle (h r : ℕ) (d : ℝ) :
    max (2*(h:ℝ) - d) 0 =
      excessAt h r d + (if r < h then 2*(h:ℝ)-d else 0) +
      (if r = h then (2*(h:ℝ)-d)/2 else 0) := by
  unfold excessAt
  rcases lt_trichotomy r h with hr|hr|hr
  · simp only [if_pos hr,if_neg hr.ne]
    rcases le_total d (2*h:ℝ) with hu|hu
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2*h-d),max_eq_right (by linarith : d-2*h ≤ (0:ℝ))]
      ring
    · rw [max_eq_right (by linarith : 2*h-d ≤ (0:ℝ)),max_eq_left (by linarith : (0:ℝ) ≤ d-2*h)]
      ring
  · simp only [if_neg (not_lt.mpr hr.ge),if_pos hr]
    rcases le_total d (2*h:ℝ) with hu|hu
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2*h-d),abs_of_nonpos (by linarith : d-2*h ≤ (0:ℝ))]
      ring
    · rw [max_eq_right (by linarith : 2*h-d ≤ (0:ℝ)),abs_of_nonneg (by linarith : (0:ℝ) ≤ d-2*h)]
      ring
  · simp [not_lt.mpr hr.le,hr.ne']

theorem cancel_linear (h M N E C : ℝ)
    (he : E = (2*h)^2 * (N-4*M) + 8*h*M +
      8*(C + ((h-1)*(2*h)*M - (h-1)*h/2*N) + (2*h*M-h*N)/2)) :
    E = 8*C := by
  rw [he]
  ring

/-- Count the contribution of an output window with u selected marks.
Summing this identity over all starts gives a second proof of the energy formula. -/
theorem over_triangle (d : ℕ) :
    d + 2 * (∑ i ∈ range d, i) = d^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    nlinarith

theorem window_split (u h : ℕ) :
    (u-h)^2+(h-u)^2 =
      (u-h)+(h-u) + 2*((∑ i ∈ range (u-h), i) + ∑ i ∈ range (h-u), i) := by
  rw [← over_triangle,← over_triangle (h-u)]
  ring

/-- At fixed selected rank t, a window of R marks contains the pair
t and t+h at exactly R-d consecutive starts when their distance d is < R. -/
theorem pair_start_count (a d R : ℕ) :
    ((range R).filter (fun i => a+d < a+i+1)).card = R-d := by
  have he : ((range R).filter (fun i => a+d < a+i+1)) = Ico d R := by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    omega
  rw [he,Nat.card_Ico]

theorem rank_count (u h : ℕ) :
    ((range u).filter (fun i => i+h < u)).card = u-h := by
  have he : ((range u).filter (fun i => i+h < u)) = range (u-h) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [he,card_range]

end
end OMA.S_oeis_a159629.Waits

-- Padded
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

theorem read_restart (a b t n : ℕ) :
    readFrom (a+t) (readFrom a b t) n = readFrom a b (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc t n 1]
    simp only [readFrom,ih,Nat.add_assoc a t n]

theorem start_mono (a n : ℕ) {b d : ℕ} (h : b ≤ d) :
    readFrom a b n ≤ readFrom a d n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact read_min (ih.trans_lt (read_step a d n).1) (read_step a d n).2

/-- The comparison uses only the two-indicators. Before each request for
a two it inserts a margin of s positions. All other requests cost one. -/
def paced (a y s : ℕ) : ℕ → ℕ
  | 0 => y
  | i+1 => if c (a+i+1) = 2 then
      sInf {t : ℕ | paced a y s i + s < t ∧ c t = 2}
    else paced a y s i + 1

theorem paced_step {a i : ℕ} (y s : ℕ) (h : c (a+i+1) = 2) :
    paced a y s i + s < paced a y s (i+1) ∧ c (paced a y s (i+1)) = 2 := by
  rw [paced,if_pos h]
  have hx := c_class_unbounded (n := a+i+1) (by omega) (paced a y s i+s)
  rw [h] at hx
  exact @Nat.sInf_mem {t : ℕ | paced a y s i + s < t ∧ c t = 2} hx

theorem paced_low (a n : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    paced a x 0 n ≤ readFrom a y n := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    obtain ⟨hl,he⟩ := read_step a y n
    rw [paced]
    split
    next h =>
      exact @Nat.sInf_le {t : ℕ | paced a x 0 n + 0 < t ∧ c t = 2}
        _ ⟨ih.trans_lt hl,he.trans h⟩
    next => omega

/-- The upper comparison pays for the two waits only. The bound on total
other waits suffices even when all those waits are consecutive. -/
theorem paced_high (a n s : ℕ) {x y : ℕ} (hxy : x ≤ y)
    (hc : waitOther (readFrom a x) n ≤ s) :
    readFrom a x n ≤ paced a y s n + waitOther (readFrom a x) n := by
  induction n with
  | zero => simpa [readFrom,paced,waitOther] using hxy
  | succ n ih =>
    obtain ⟨hl,he⟩ := read_step a x n
    rw [waitOther] at hc ⊢
    have hn : waitOther (readFrom a x) n ≤ s := by omega
    have hi := ih hn
    by_cases h : c (a+n+1) = 2
    · obtain ⟨ht,hu⟩ := paced_step y s h
      have hle : readFrom a x (n+1) ≤ paced a y s (n+1) :=
        read_min (by omega) (hu.trans h.symm)
      omega
    · rw [paced,if_neg h,if_neg (fun h' => h (he.symm.trans h') : c (readFrom a x (n+1)) ≠ 2)]
      unfold gap
      omega

theorem paced_bracket (a x y z n s : ℕ) (hl : x ≤ y) (hu : y ≤ z)
    (hc : waitOther (readFrom a y) n ≤ s) :
    paced a x 0 n ≤ y + n + waitTwo (readFrom a y) n + s ∧
    y + n + waitTwo (readFrom a y) n ≤ paced a z s n := by
  have hlo := paced_low a n hl
  have hhi := paced_high a n s hu hc
  have h := wait_split _ (read_inc a y) n
  rw [show readFrom a y 0 = y by rfl] at h
  omega

/-- A high (low) cost forces the same one-sided test throughout the
right (left) interval of independent initial positions. -/
theorem forced_tests (a y n s d e : ℕ) (hc : waitOther (readFrom a y) n ≤ s) :
    (2*n+e+d ≤ n + waitTwo (readFrom a y) n →
      ∀ z ∈ Icc y (y+d), z + 2*n+e ≤ paced a z s n) ∧
    (n + waitTwo (readFrom a y) n + s + d + e ≤ 2*n →
      ∀ x ∈ Icc (y-d) y, paced a x 0 n + e ≤ x+2*n) := by
  constructor
  · intro h z hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    have := (paced_bracket a y y z n s le_rfl hl hc).2
    omega
  · intro h x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    have := (paced_bracket a x y y n s hu le_rfl hc).1
    omega

end
end OMA.S_oeis_a159629.Waits

-- Grid
namespace OMA.S_oeis_a159629.Waits
noncomputable section
open Finset

/-- This predicate reads only the two-indicators of the two words.
When e ≤ n, both comparisons can be decided within 3*n+d output sites. -/
def badGrid (n s d e a z : ℕ) : Prop :=
  z+d+2*n+e ≤ paced a (z+d) s n ∨ paced a z 0 n + e ≤ z+2*n

theorem grid_capture (a y z n s d e : ℕ) (hl : z ≤ y) (hu : y ≤ z+d)
    (hb : s+d+e ≤ Nat.dist (waitTwo (readFrom a y) n) n) :
    s < waitOther (readFrom a y) n ∨ badGrid n s d e a z := by
  by_cases h : s < waitOther (readFrom a y) n
  · exact Or.inl h
  right
  obtain ⟨hp,hm⟩ := forced_tests a y n s d e (le_of_not_gt h)
  unfold badGrid
  rw [Nat.dist] at hb
  by_cases hbig : 2*n+e+d ≤ n + waitTwo (readFrom a y) n
  · exact Or.inl (hp hbig (z+d) (mem_Icc.mpr (by omega)))
  · exact Or.inr (hm (by omega) z (mem_Icc.mpr (by omega)))

theorem grid_spacing {n d x y a b : ℕ}
    (hx : a ≤ x) (hy : y ≤ b+d) (hg : x+n ≤ y) :
    a+n ≤ b+d := by omega

/-- An upper bound on the number of rows that can be atypical. The
hypothesis hcap can come from a maximum ordered matching in the grid:
all subsets of the given start pairs inherit the separation constraints. -/
theorem grid_exception_count (I : Finset ℕ) (a y z : ℕ → ℕ) (n s d e cap : ℕ)
    (hl : ∀ i ∈ I, z i ≤ y i)
    (hu : ∀ i ∈ I, y i ≤ z i+d)
    (hb : ∀ i ∈ I, s+d+e ≤ Nat.dist (waitTwo (readFrom (a i) (y i)) n) n)
    (hcap : ∀ J : Finset ℕ, J ⊆ I →
        (∀ i ∈ J, badGrid n s d e (a i) (z i)) → J.card ≤ cap) :
    (s+1)*I.card ≤ (s+1)*cap + ∑ i ∈ I, waitOther (readFrom (a i) (y i)) n := by
  classical
  let V := fun i => waitOther (readFrom (a i) (y i)) n
  let P := fun i => V i ≤ s
  have hj : (I.filter P).card ≤ cap := by
    apply hcap _ (filter_subset _ _)
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact (grid_capture _ _ _ _ _ _ _ (hl i hi) (hu i hi) (hb i hi)).resolve_left
      (not_lt.mpr hv)
  have ht : (s+1)*(I.filter (fun i => ¬ P i)).card ≤ ∑ i ∈ I, V i := by
    rw [mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    have hsub : (∑ i ∈ I.filter (fun i => ¬ P i), V i) ≤ ∑ i ∈ I, V i := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      exact Nat.zero_le _
    apply le_trans _ hsub
    apply sum_le_sum
    intro i hi
    exact Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
  have he := card_filter_add_card_filter_not (s := I) P
  rw [← he,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hj) ht

/-- Double counting occurrences of rank-separated selected pairs.
The indices X are starts, the indices Y are first members of pairs. -/
theorem rank_window_absolute {X Y : Type*} [Fintype X] [Fintype Y]
    (h : ℝ) (u : X → ℝ) (d : Y → ℝ) (pairs : X → Y → ℝ)
    (hr : ∀ x, ∑ i, pairs x i = max (u x-h) 0)
    (hc : ∀ i, ∑ x, pairs x i = max (2*h-d i) 0)
    (hm : ∑ x, u x = 2*h*Fintype.card Y)
    (hd : ∑ i, d i = h*Fintype.card X) :
    ∑ x, |u x-h| = ∑ i, |2*h-d i| := by
  have ha (v : ℝ) : |v| = 2*max v 0-v := by
    rcases le_total v 0 with hv|hv
    · rw [abs_of_nonpos hv,max_eq_right hv]; ring
    · rw [abs_of_nonneg hv,max_eq_left hv]; ring
  simp_rw [ha,← hr,← hc]
  rw [sum_sub_distrib,sum_sub_distrib (s := (univ : Finset Y)),
    ← mul_sum,← mul_sum,sum_comm (f := pairs)]
  simp only [sum_sub_distrib,hm,hd,sum_const,card_univ,nsmul_eq_mul]
  ring

end
end OMA.S_oeis_a159629.Waits
