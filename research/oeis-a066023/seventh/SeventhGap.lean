import OMAStatements.S_oeis_a066023

/-!
A height bound in the primitive coordinates of the R4 reduction of A066023.
This file proves a necessary condition. It does not use the conjecture.
-/

namespace SeventhGap

private theorem carries {n a d c : ℤ}
    (ha : 0 < a) (hcop : IsCoprime a (a-d))
    (hc : c*(a*n^2+(a-d))=n*(a-d)^3-a^3) :
    ∃ j w : ℤ, a*j+c=n*d^2 ∧ (n-1)*w=3*(a-d)*d+2*c+d*j ∧
      n+1 ∣ 2*(7*d^2-4*w)*(j^2-d*j+d^2-w) := by
  have hdv : a ∣ (a-d)*(n*d^2-c) := by
    refine ⟨a^2+c*n^2+n*(a-d)*(2*d-a), ?_⟩
    linear_combination -hc
  obtain ⟨j,hj⟩ := hcop.dvd_of_dvd_mul_left hdv
  have he : a*j+c=n*d^2 := by linear_combination -hj
  have hr : (n-1)*a^2+((n^2+1)*j-3*d*n)*a-d^2*n*(n^2-2)-d*j=0 := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination -hc + (a*n^2+(a-d))*he
  let w := a^2-3*a*d+a*j*n+a*j-d^2*n^2-d^2*n+3*d^2
  have hw : (n-1)*w=3*(a-d)*d+2*c+d*j := by
    dsimp only [w]
    linear_combination hr - 2*he
  refine ⟨j,w,he,hw,?_⟩
  let M := 2*j-3*d
  let X := 2*d^2-w
  let U := 7*d^2-4*w
  let V := j^2-d*j+d^2-w
  have h₁ : U = 2*X*(n+1)-M*(2*a-d) := by
    dsimp only [U,X,M]
    linear_combination 2*hw+4*he
  have h₂ : 2*V = X*(n+1)-M*(a-d-j) := by
    dsimp only [V,X,M]
    linear_combination hw+2*he
  have hv : n+1 ∣ (2*a-d)*(a-d-j) := by
    refine ⟨a^2-3*a*d+a*j*n-a*j-d^2*n^2+d^2*n+d^2, ?_⟩
    linear_combination -hr
  change n+1 ∣ 2*U*V
  rw [show 2*U*V = U*(2*V) by ring, h₁, h₂]
  obtain ⟨s,hs⟩ := hv
  refine ⟨2*X^2*(n+1)-X*M*(2*(a-d-j)+(2*a-d))+M^2*s,?_⟩
  linear_combination M^2*hs

private theorem nonzero {n a d j w : ℤ}
    (hn : 1024 ≤ n) (ha : 0 < a) (hd : 1 ≤ d) (hj : d^2 ≤ j)
    (hw : w ≤ 3*d+2) (hwide : (n-1)*w ≤ (3*d+2)*a+d*j)
    (hlin : (2*j-3*d)*a=(2*d^2-w)*n-3*d^2+d*j+w) :
    7*d^2-4*w ≠ 0 ∧ j^2-d*j+d^2-w ≠ 0 := by
  constructor
  · intro hz
    have hd2 : d ≤ 2 := by
      by_contra! h
      nlinarith only [hz,hw,h,mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ d by omega)]
    interval_cases d
    · omega
    · norm_num at hz hj hwide hlin
      have h7 : w = 7 := by omega
      rw [h7] at hwide hlin
      have h4 := mul_le_mul_of_nonneg_right (show 0 ≤ j-4 by omega) (show 0 ≤ a-1 by omega)
      have h5 := mul_le_mul_of_nonneg_right (show 0 ≤ j-4 by omega) (show 0 ≤ a-2 by
        by_contra! h
        have heq : a = 1 := by omega
        rw [heq] at hlin
        linarith only [hn,hlin])
      nlinarith only [hn,hwide,hlin,h4,h5,ha,hj]
  · intro hz
    by_cases h3 : 3 ≤ d
    · have h4 : 0 ≤ j-d := by nlinarith only [hj,h3,sq_nonneg (d-1)]
      nlinarith only [hz,hw,h3,mul_nonneg (show 0≤d-3 by omega) (show 0 ≤ d by omega),
        mul_nonneg (show 0≤j-2 by omega) h4,hj]
    have hd2 : d ≤ 2 := by omega
    interval_cases d
    · norm_num at hz hw hj hlin
      have hle : j≤2 := by nlinarith only [hz,hw,sq_nonneg (j-3)]
      interval_cases j <;> norm_num at hz hlin <;> nlinarith only [hz,hlin,hn,ha,congrArg (fun z : ℤ => z*n) hz]
    · norm_num at hz hw hj
      nlinarith only [hz,hw,hj,sq_nonneg (j-4)]



private theorem bounds {n a d j w c : ℤ}
    (hd : 1 ≤ d) (ha : 0 < a) (han : a < n) (hda : d < a) (hh : 8*d^3 < a)
    (hc : 0 < c) (hc' : c < a)
    (hj : a*j+c=n*d^2) (hw : (n-1)*w=3*(a-d)*d+2*c+d*j) :
    d^2 ≤ j ∧ j ≤ 6*d^3 ∧ 0 < w ∧ w ≤ 3*d+2 := by
  have h₁ : d^2 ≤ j := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_left (show j+1≤d^2 by omega) ha.le
    nlinarith only [hp,hj,hc',mul_le_mul_of_nonneg_right han.le (sq_nonneg d)]
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) h₁
  have hn : 0 < n := by omega
  have hs : 8*(d*j)<n := by
    apply lt_of_mul_lt_mul_left (a:=a) _ ha.le
    nlinarith only [congrArg (fun z : ℤ => d*z) hj,mul_pos hc (show 0<d by omega),mul_lt_mul_of_pos_right hh hn]
  have hwp : 0 < w := by
    apply (mul_pos_iff_of_pos_left (show 0<n-1 by omega)).mp
    rw [hw]
    have : 0 < a-d := by omega
    positivity
  have hwle : (n-1)*w ≤ (3*d+2)*a+d*j := by
    nlinarith only [hw,hc',sq_nonneg d]
  have hwup : w ≤ 3*d+2 := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_left (show 3*d+3≤w by omega) (show 0≤n-1 by omega)
    have hq := mul_le_mul_of_nonneg_left (show a≤n-1 by omega) (show 0≤3*d+2 by omega)
    linarith only [hp,hq,hwle,hs,show 2≤n by omega]
  have hna : n ≤ 6*d*a := by
    have he := mul_le_mul_of_nonneg_left (show 1≤w by omega) (show 0≤n-1 by omega)
    have hf := mul_le_mul_of_nonneg_right (show 1≤d by omega) ha.le
    nlinarith only [he,hwle,hs,hf,hh,one_le_pow₀ hd (n:=3)]
  have h₂ : j ≤ 6*d^3 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hj,hc,mul_le_mul_of_nonneg_right hna (sq_nonneg d)]
  exact ⟨h₁,h₂,hwp,hwup⟩

private theorem impossible {n a d j w c : ℤ}
    (hd : 1 ≤ d) (ha : 0 < a) (han : a < n) (hda : d < a) (hn : n < a^2)
    (hc : 0 < c) (hc' : c < a)
    (hj : a*j+c=n*d^2) (hw : (n-1)*w=3*(a-d)*d+2*c+d*j)
    (hv : n+1 ∣ 2*(7*d^2-4*w)*(j^2-d*j+d^2-w)) : n < 1024*d^8 := by
  by_contra! h
  have h₆ : d^6 ≤ d^8 := pow_le_pow_right₀ hd (by decide)
  have h₂ : d^2 ≤ d^6 := pow_le_pow_right₀ hd (by decide)
  have hn' : 1024 ≤ n := by nlinarith only [h,one_le_pow₀ hd (n:=8)]
  have hh : 8*d^3 < a := by
    by_contra! h₁
    have hs := pow_le_pow_left₀ ha.le h₁ 2
    nlinarith only [h₆,h,hs,hn,pow_nonneg (show 0 ≤ d by omega) 8]
  obtain ⟨hlo,hup,hpos,hmax⟩ := bounds hd ha han hda hh hc hc' hj hw
  have hwide : (n-1)*w ≤ (3*d+2)*a+d*j := by nlinarith only [hw,hc',sq_nonneg d]
  have hlin : (2*j-3*d)*a=(2*d^2-w)*n-3*d^2+d*j+w := by
    linear_combination hw+2*hj
  obtain ⟨h₁,h₃⟩ := nonzero hn' ha hd hlo hmax hwide hlin
  have hu : |7*d^2-4*w| ≤ 13*d^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hmax,hpos,hd,sq_nonneg (d-1)]
  have hj0 : 0 ≤ j := (sq_nonneg d).trans hlo
  have hz : |j^2-d*j+d^2-w| ≤ 37*d^6 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [h₂,hmax,hd,sq_nonneg (j-d),sq_nonneg j,sq_nonneg (d-1)]
    · nlinarith only [h₂,hpos,pow_le_pow_left₀ hj0 hup 2,mul_nonneg (show 0 ≤ d by omega) hj0]
  have htop := mul_le_mul hu hz (abs_nonneg _) (by positivity)
  have hvabs : n+1 ∣ |2*(7*d^2-4*w)*(j^2-d*j+d^2-w)| := by
    rcases le_total 0 (2*(7*d^2-4*w)*(j^2-d*j+d^2-w)) with he|he
    · rwa [abs_of_nonneg he]
    · rw [abs_of_nonpos he]
      exact dvd_neg.mpr hv
  have hlow := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) h₁) h₃))
    hvabs
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at hlow
  nlinarith only [h,htop,hlow,pow_nonneg (show 0 ≤ d by omega) 8]

/-- The full small-direction range of R4, without a shifted-integrality hypothesis. -/
theorem gap_bound {n a b : ℤ}
    (hb : 0 < b) (hba : b < a) (han : a < n) (hna : n < a^2)
    (hcop : IsCoprime a b) (hheight : n*a < b^3)
    (hdiv : a*n^2+b ∣ n^7+1) : n < 1024*(a-b)^8 := by
  have ha : 0 < a := hb.trans hba
  have hn : 0 < n := ha.trans han
  have hs : 0 < a*n^2+b := by positivity
  obtain ⟨D,hD⟩ := hdiv
  let c := n*(b^2-b*(a*n^2)+(a*n^2)^2)-a^3*D
  have hc : c*(a*n^2+b) = n*b^3-a^3 := by
    dsimp only [c]
    linear_combination a^3*hD
  have hp : 0 < c := by
    apply (mul_pos_iff_of_pos_right hs).mp
    rw [hc]
    nlinarith only [mul_lt_mul_of_pos_left hheight hn,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ han ha.le (by decide : (2:ℕ)≠0)) ha]
  have hc' : c < a := by
    apply lt_of_mul_lt_mul_right _ hs.le
    rw [hc]
    nlinarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hba hb.le (by decide : (3:ℕ)≠0)) hn,
      mul_lt_mul_of_pos_right han (show 0<a^2*n by positivity),mul_pos ha hb,pow_pos ha 3]
  have hsub : a-(a-b)=b := by ring
  obtain ⟨j,w,hj,hw,hv⟩ := carries (d:=a-b) (n:=n) (c:=c) ha (hsub.symm ▸ hcop)
    (by rw [hsub]; exact hc)
  exact impossible (by omega) ha han (by omega) hna hp hc' hj hw hv

end SeventhGap
