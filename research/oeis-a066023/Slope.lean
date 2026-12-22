import OMAStatements.S_oeis_a066023

/-!
A uniform restriction on the reduced numerator of (m+1)/(n+1).
The cubic multiplier makes the middle three coefficients vanish.
-/

namespace Geespe.Slope

private def A (z c : ℤ) := z^3+5*c*z^2+9*c^2*z+6*c^3
private def B (z c : ℤ) := z^3-2*c*z^2+2*c^2*z-c^3
private def C (z c : ℤ) := 6*z^3+9*c*z^2+5*c^2*z+c^3
private def W (n a b c : ℤ) := a^7*A (n*a) c+c^7*C (n*a) c-b^7*B (n*a) c

private lemma pade (z c : ℤ) :
    (z+c)^7*B z c = z^7*A z c - c^7*C z c := by
  unfold A B C
  ring

private lemma divides {n m a b c : ℤ} (h : n^7+1 ∣ m^7+1)
    (hs : m*b = n*a+c) : n^7+1 ∣ W n a b c := by
  obtain ⟨q,hq⟩ := h
  have he : (n*a+c)^7+b^7 = (n^7+1)*q*b^7 := by
    rw [← hs,mul_pow,← hq]
    ring
  refine ⟨a^7*A (n*a) c-q*b^7*B (n*a) c, ?_⟩
  unfold W
  linear_combination pade (n*a) c - B (n*a) c * he

private lemma positive {n a b c : ℤ} (hn : 1 < n) (hb : 0 < b)
    (hc : 0 < c) (ha : a = b+c) : 0 < W n a b c := by
  have ha0 : 0 < a := by omega
  have hab : b^7 ≤ a^7 := pow_le_pow_left₀ hb.le (by omega) 7
  have e : W n a b c =
      (a^7-b^7)*(n*a)*((n*a)^2+2*c^2) +
      a^7*(5*c*(n*a)^2+7*c^2*(n*a)+6*c^3) +
      c^7*C (n*a) c + b^7*(2*c*(n*a)^2+c^3) := by
    unfold W A B
    ring
  rw [e]
  have h₀ := sub_nonneg.mpr hab
  have hn0 : 0 < n := by omega
  unfold C
  positivity

private lemma leading {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : a = b+c) :
    a^7-b^7+6*c^7 ≤ 7*c*a^6 := by
  rw [ha]
  have h : 0 < 21*b^5*c^2+70*b^4*c^3+105*b^3*c^4+84*b^2*c^5+35*b*c^6 := by
    positivity
  linarith only [h]

private lemma bound {n a b c : ℤ} (hn : 1 < n) (hb : 0 < b)
    (hc : 0 < c) (ha : a = b+c) :
    W n a b c ≤ 7*c*a^9*(n+1)^3 := by
  have hn0 : 0 < n := by omega
  have ha0 : 0 < a := by omega
  have hac : c ≤ a := by omega
  have h7 := pow_le_pow_left₀ hc.le hac 7
  have hb7 := pow_le_pow_left₀ hb.le (show b ≤ a by omega) 7
  have hl := leading hb hc ha
  have h2 : 5*a^7+9*c^7+2*b^7 ≤ 21*a^7 := by
    linarith only [h7,hb7,show 0 < a^7 by positivity]
  have h1 : (9*a^7+5*c^7-2*b^7)*c ≤ 21*a^8 := by
    have h' : 9*a^7+5*c^7-2*b^7 ≤ 21*a^7 := by
      linarith only [h7,show 0 < a^7 by positivity,show 0 < b^7 by positivity]
    linarith only [mul_le_mul_of_nonneg_right h' hc.le,
      mul_le_mul_of_nonneg_left hac (show 0 ≤ 21*a^7 by positivity)]
  have h0 : (6*a^7+c^7+b^7)*c^2 ≤ 7*a^9 := by
    have h' : 6*a^7+c^7+b^7 ≤ 7*a^7 := by
      have ha6 := congrArg (fun z : ℤ => z*a^6) ha
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hac 6) hc.le,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (show b ≤ a by omega) 6) hb.le,ha6]
    linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg c),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hac 2) (show 0 ≤ 7*a^7 by positivity)]
  unfold W A B C
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (n*a)^3 by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ c*(n*a)^2 by positivity),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ c*n*a by positivity),
    mul_le_mul_of_nonneg_right h0 hc.le]

theorem slope_bound {n m a b : ℤ} (hn : 1 < n) (hb : 0 < b) (hab : b < a)
    (hs : (m+1)*b = (n+1)*a) (h : n^7+1 ∣ m^7+1) :
    n^7+1 ≤ 7*(a-b)*a^9*(n+1)^3 := by
  have hd := divides (a := a) (b := b) (c := a-b) h (by linarith only [hs])
  have hp := positive hn hb (sub_pos.mpr hab) (show a = b+(a-b) by ring)
  exact (Int.le_of_dvd hp hd).trans (bound hn hb (sub_pos.mpr hab) (by ring))

theorem numerator {n m a b : ℤ} (hn : 1 < n) (hb : 0 < b) (hab : b < a)
    (hs : (m+1)*b = (n+1)*a) (h : n^7+1 ∣ m^7+1) :
    n^4 < 7*a^10 := by
  have hn0 : 0 < n := by omega
  have ha : 2 ≤ a := by omega
  have ha0 : 0 < a := by omega
  by_cases hsmall : n ≤ 3*a
  · have h6 : (2:ℤ)^6 ≤ a^6 := pow_le_pow_left₀ (by decide) ha 6
    linarith only [pow_le_pow_left₀ hn0.le hsmall 4,
      mul_le_mul_of_nonneg_right h6 (show 0 ≤ a^4 by positivity),show 0 < a^4 by positivity]
  have hm : (a-b)*(n+1)^3 ≤ a*n^3 := by
    have h1 := mul_le_mul_of_nonneg_right (show 3*a ≤ n by omega)
      (show 0 ≤ 3*n^2+3*n+1 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega)
      (show 0 ≤ (n+1)^3 by positivity)
    linarith only [h1,h2,sq_nonneg n,hn0]
  have hu := slope_bound hn hb hab hs h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ n^3 by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_left hm (show 0 ≤ 7*a^9 by positivity)]

end Geespe.Slope

#print axioms Geespe.Slope.slope_bound
#print axioms Geespe.Slope.numerator
