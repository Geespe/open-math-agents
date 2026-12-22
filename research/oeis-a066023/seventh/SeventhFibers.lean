import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
Finite coefficient comparisons for the polynomial cases of A066023.
The local argument producing these hypotheses is in SeventhFibers.md.
Here W r j is the coefficient of pi^r T^j in F^a modulo pi^4.
The order two and order three equations are multiplied by 2 and 6.
-/

namespace SeventhFibers

/-- Values of i + b/i on the six units of the field with seven elements. -/
def values (b : ℕ) : Finset ℕ :=
  {(1+b)%7, (2+4*b)%7, (3+5*b)%7, (4+2*b)%7, (5+3*b)%7, (6+6*b)%7}

theorem many_outputs (b : ℕ) (hb : b < 7) (h : 5 ≤ (values b).card) : b = 0 := by
  interval_cases b
  · rfl
  all_goals exfalso; revert h; decide

/-- Coefficient index before the shift by 7wi, for i between 1 and 3. -/
def back (k w i l : ℕ) : ℕ := (l + 21*k - 7*w*i) % (7*k)

abbrev Row := ℕ → ℕ → ZMod 7

/-- x = 1 when the extra center is in the disk, x = 0 otherwise. -/
def deg (k a x : ℕ) := (k+x)*a
def pick (k w a x : ℕ) := if x = 1 ∧ w = 5 then a else deg k a x
def bound (k a r : ℕ) :=
  min 20 (20*k/6 + r - if k = 2 ∧ a = 0 then 1 else 0)

structure Conditions (k w a x : ℕ) (W : Row) : Prop where
  nz : W 0 (pick k w a x) ≠ 0
  high : ∀ r j : ℕ, deg k a x + r < j → W r j = 0
  low : x = 0 → W 0 0 = 0 → ∀ r j : ℕ, j+r*k < k*a → W r j = 0
  eq1 : ∀ l : ℕ, bound k a 1 < l → l < 7*k →
    W 1 l + W 0 (back k w 1 l) = 0
  eq2 : ∀ l : ℕ, bound k a 2 < l → l < 7*k →
    2 * W 2 l + 2 * W 1 (back k w 1 l) +
      W 0 (back k w 2 l) - W 0 (back k w 1 l) = 0
  eq3 : ∀ l : ℕ, bound k a 3 < l → l < 7*k →
    6 * W 3 l + 6 * W 2 (back k w 1 l) +
      3 * (W 1 (back k w 2 l) - W 1 (back k w 1 l)) +
      W 0 (back k w 3 l) - 3 * W 0 (back k w 2 l) +
      2 * W 0 (back k w 1 l) = 0

abbrev absent (k w a x r j : ℕ) :=
  deg k a x + r < j ∨
  (x = 0 ∧ bound k a 1 < 7*w ∧ 7*w < 7*k ∧ deg k a x + 1 < 7*w ∧
    back k w 1 (7*w) = 0 ∧ j+r*k < k*a)

variable {k w a x : ℕ} {W : Row}

theorem away (h : Conditions k w a x W) (r j : ℕ)
    (hp : absent k w a x r j) : W r j = 0 := by
  rcases hp with hi | ⟨hx, h1, h2, hd, hb, hl⟩
  · exact h.high r j hi
  · have z := h.eq1 (7*w) h1 h2
    rw [h.high 1 _ hd, zero_add, hb] at z
    exact h.low hx z r j hl

theorem first (h : Conditions k w a x W) (l : ℕ)
    (hM : bound k a 1 < l) (hk : l < 7*k) (hd : deg k a x+1 < l)
    (he : back k w 1 l = pick k w a x) : False := by
  have e := h.eq1 l hM hk
  rw [h.high 1 l hd, zero_add, he] at e
  exact h.nz e

theorem second (h : Conditions k w a x W) (l : ℕ)
    (hM : bound k a 2 < l) (hk : l < 7*k) (hd : deg k a x+2 < l)
    (h1 : absent k w a x 1 (back k w 1 l)) (h0 : absent k w a x 0 (back k w 1 l))
    (he : back k w 2 l = pick k w a x) : False := by
  have e := h.eq2 l hM hk
  rw [h.high 2 l hd, away h _ _ h1, away h _ _ h0, he] at e
  simp only [mul_zero, add_zero, zero_add, sub_zero] at e
  exact h.nz e

theorem third (h : Conditions k w a x W) (l : ℕ)
    (hM : bound k a 3 < l) (hk : l < 7*k) (hd : deg k a x+3 < l)
    (h21 : absent k w a x 2 (back k w 1 l)) (h12 : absent k w a x 1 (back k w 2 l))
    (h11 : absent k w a x 1 (back k w 1 l)) (h02 : absent k w a x 0 (back k w 2 l))
    (h01 : absent k w a x 0 (back k w 1 l))
    (he : back k w 3 l = pick k w a x) : False := by
  have e := h.eq3 l hM hk
  rw [h.high 3 l hd, away h _ _ h21, away h _ _ h12, away h _ _ h11,
      away h _ _ h02, away h _ _ h01, he] at e
  simp only [mul_zero, add_zero, zero_add, sub_zero] at e
  exact h.nz e

theorem obstruction (k w a : ℕ) (W : Row) (hk : k = 2 ∨ k = 3 ∨ k = 6)
    (hw : w = 1 ∨ w = k-1) (ha : a ≤ 3) (h : Conditions k w a 0 W) : False := by
  rcases hk with rfl | rfl | rfl
  · have : w = 1 := by omega
    subst w
    interval_cases a
    · apply first h 7 <;> decide
    · apply first h 9 <;> decide
    · apply first h 11 <;> decide
    · apply first h 13 <;> decide
  · rcases hw with rfl | rfl <;> interval_cases a
    · apply second h 14 <;> decide
    · apply second h 17 <;> decide
    · apply first h 13 <;> decide
    · apply first h 16 <;> decide
    · apply first h 14 <;> decide
    · apply first h 17 <;> decide
    · apply first h 20 <;> decide
    · apply second h 16 <;> decide
  · rcases hw with rfl | rfl <;> interval_cases a
    · apply third h 21 <;> decide
    · apply third h 27 <;> decide
    · apply second h 26 <;> decide
    · apply first h 25 <;> decide
    · apply first h 35 <;> decide
    · apply first h 41 <;> decide
    · apply second h 40 <;> decide
    · apply third h 39 <;> decide

theorem extra_center (w a : ℕ) (W : Row) (hw : w = 1 ∨ w = 5)
    (ha : a ≤ 2) (h : Conditions 6 w a 1 W) : False := by
  rcases hw with rfl | rfl <;> interval_cases a
  · apply third h 21 <;> decide
  · apply second h 21 <;> decide
  · apply first h 21 <;> decide
  · apply first h 35 <;> decide
  · apply first h 36 <;> decide
  · apply first h 37 <;> decide

end SeventhFibers

#print axioms SeventhFibers.many_outputs
#print axioms SeventhFibers.obstruction
#print axioms SeventhFibers.extra_center
