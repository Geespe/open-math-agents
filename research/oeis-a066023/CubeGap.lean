import OMAStatements.S_oeis_a066023

/-! A partial result towards A066023. The last theorem gives the new gap.
The two CubeGCD sections below are taken from LittleMimir's work in R5. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a066023.R5.lean (via LTS Wiki)
namespace LittleMimir.A066023.CubeGCD

private def first {R : Type*} [CommRing R] (n h : R) : R :=
  -18 * h^7 - 161 * n * h^2 - n * h^9 + 126 * n^2 * h^4 +
    42 * n^3 * h^6 + 70 * n^4 * h - 210 * n^5 * h^3

private def second {R : Type*} [CommRing R] (n h : R) : R :=
  -1351 * h^2 + h^9 + 378 * n * h^4 + 30 * n^2 * h^6 +
    938 * n^3 * h - 1050 * n^4 * h^3 - 378 * n^6

private theorem dvd_remainders (n h : ℤ) (hd : n^7+1 ∣ (n^3-h)^7+1) :
    n^7+1 ∣ first n h ∧ n^7+1 ∣ h * second n h := by
  let N := n^7+1
  let R := -h^7 + 21*n*h^2 - 35*n^2*h^4 + 7*n^3*h^6 -
    7*n^4*h + 35*n^5*h^3 - 21*n^6*h^5
  have hR : N ∣ R := by
    have hEq : (n^3-h)^7+1 =
        N * (1-n^7+n^14+7*n^4*(1-n^7)*h+21*n*(n^7-1)*h^2-
          35*n^5*h^3+35*n^2*h^4)+R := by dsimp [N, R]; ring
    rw [hEq] at hd
    exact (dvd_add_right (dvd_mul_right N _)).mp hd
  constructor
  · have he : (-10+n*h^2+7*n^4*h)*R =
        N * (28*h^7-49*n*h^2+245*n^2*h^4-147*n^3*h^6)+first n h := by
      dsimp [N, R, first]; ring
    have hm := hR.mul_left (-10+n*h^2+7*n^4*h)
    rw [he] at hm
    exact (dvd_add_right (dvd_mul_right N _)).mp hm
  · have he : (-h^3+54*n^2-7*n^3*h^2-28*n^6*h)*R =
        N * (1351*h^3-399*n*h^5-49*n^2*h^7+196*n^3*h^2-
          980*n^4*h^4+588*n^5*h^6)+h*second n h := by
      dsimp [N, R, second]; ring
    have hm := hR.mul_left (-h^3+54*n^2-7*n^3*h^2-28*n^6*h)
    rw [he] at hm
    exact (dvd_add_right (dvd_mul_right N _)).mp hm

private def P (t : ℚ) : ℚ := t^3 + 30*t^2 - 1050*t - 378
private def Q (t : ℚ) : ℚ := -t^3 + 42*t^2 - 210*t

private theorem P_mono {a b : ℚ} (ha : 20 ≤ a) (hab : a ≤ b) : P a ≤ P b := by
  have hb : 20 ≤ b := ha.trans hab
  have ha2 : 400 ≤ a^2 := by nlinarith only [mul_nonneg (show 0 ≤ a-20 by linarith) (show 0 ≤ a+20 by linarith)]
  have hb2 : 400 ≤ b^2 := by nlinarith only [mul_nonneg (show 0 ≤ b-20 by linarith) (show 0 ≤ b+20 by linarith)]
  have hab2 : 400 ≤ a*b := by nlinarith only [ha, hb, mul_nonneg (show 0 ≤ a-20 by linarith) (show 0 ≤ b-20 by linarith)]
  have hfac : 0 ≤ b^2+a*b+a^2+30*(a+b)-1050 := by linarith only [ha2, hb2, hab2, ha, hb]
  have h := mul_nonneg (sub_nonneg.mpr hab) hfac
  unfold P
  nlinarith only [h]

private theorem Q_mono {a b : ℚ} (ha : 20 ≤ a) (hab : a ≤ b) (hb : b ≤ 21) : Q a ≤ Q b := by
  have ha' := hab.trans hb
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha2 : a^2 ≤ 441 := by
    have h := pow_le_pow_left₀ ha0 ha' 2
    norm_num at h
    exact h
  have hb2 : b^2 ≤ 441 := by
    have h := pow_le_pow_left₀ hb0 hb 2
    norm_num at h
    exact h
  have hab2 : a*b ≤ 441 := by nlinarith only [mul_le_mul ha' hb hb0 (show (0:ℚ) ≤ 21 by norm_num)]
  have hfac : 0 ≤ -(b^2+a*b+a^2)+42*(a+b)-210 := by linarith only [ha2, hb2, hab2, ha, hab]
  have h := mul_nonneg (sub_nonneg.mpr hab) hfac
  unfold Q
  nlinarith only [h]

private theorem no_zero_scaled {t r s z : ℚ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1/1000000) (hrst : r^3 = t*s)
    (hP : P t + (938*r*s^2+378*r^4*s-1351*r^2*s^4) = 0)
    (hQ : Q t + (70*r*s^2+126*r^4*s-18*r^7-161*r^2*s^4) = (1+s^7)*z) :
    4841 < z ∧ z < 4842 := by
  have hrr2 : r^2 ≤ 1 := by simpa using (pow_le_pow_left₀ hr hr1 2)
  have hrr4 : r^4 ≤ 1 := by simpa using (pow_le_pow_left₀ hr hr1 4)
  have hss2 := pow_le_pow_left₀ hs hs1 2
  have hss4 := pow_le_pow_left₀ hs hs1 4
  have heup : 938*r*s^2+378*r^4*s-1351*r^2*s^4 < 1/1000 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right hrr4 hs
    have h3 : 0 ≤ r^2*s^4 := by positivity
    norm_num at hss2 ⊢
    nlinarith only [h1, h2, h3, hss2, hs1]
  have helo : -(1/1000) < 938*r*s^2+378*r^4*s-1351*r^2*s^4 := by
    have h1 : 0 ≤ r*s^2 := by positivity
    have h2 : 0 ≤ r^4*s := by positivity
    have h3 := mul_le_mul_of_nonneg_right hrr2 (show 0 ≤ s^4 by positivity)
    norm_num at hss4 ⊢
    nlinarith only [h1, h2, h3, hss4]
  have htlo : 20 ≤ t := by
    by_contra! hlt
    have ht2 : t^2 ≤ 400 := by
      have h := pow_le_pow_left₀ ht hlt.le 2
      norm_num at h
      exact h
    have h := mul_nonpos_of_nonneg_of_nonpos ht (show t^2+30*t-1050 ≤ 0 by linarith only [ht2, hlt])
    unfold P at hP
    nlinarith only [hP, heup, h]
  have hthi : t ≤ 21 := by
    by_contra! hlt
    have hh := P_mono (a := 21) (by norm_num) hlt.le
    norm_num [P] at hh hP
    linarith only [hP, helo, hh]
  have hlo : 209587/10000 ≤ t := by
    by_contra! hlt
    have hh := P_mono htlo hlt.le
    norm_num [P] at hh hP
    linarith only [hP, heup, hh]
  have hhi : t ≤ 209589/10000 := by
    by_contra! hlt
    have hh := P_mono (a := 209589/10000) (by norm_num) hlt.le
    norm_num [P] at hh hP
    linarith only [hP, helo, hh]
  have hr7 : r^7 ≤ 441*s^2 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ r^6 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hthi hs
    have h3 := pow_le_pow_left₀ (show 0 ≤ t*s by positivity) h2 2
    nlinarith only [h1, h3, congrArg (fun x : ℚ => x^2) hrst]
  have qlo := Q_mono (by norm_num : (20:ℚ) ≤ 209587/10000) hlo hthi
  have qhi := Q_mono htlo hhi (by norm_num : (209589/10000:ℚ) ≤ 21)
  norm_num [Q] at qlo qhi
  unfold Q at hQ
  have hlow : 48414/10 < (1+s^7)*z := by
    have h1 : 0 ≤ r*s^2 := by positivity
    have h2 : 0 ≤ r^4*s := by positivity
    have h3 := mul_le_mul_of_nonneg_right hrr2 (show 0 ≤ s^4 by positivity)
    norm_num at hss2 hss4
    nlinarith only [hQ, qlo, h1, h2, h3, hr7, hss2, hss4]
  have hhigh : (1+s^7)*z < 48415/10 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right hrr4 hs
    have h3 : 0 ≤ r^7 := by positivity
    have h4 : 0 ≤ r^2*s^4 := by positivity
    norm_num at hss2
    nlinarith only [hQ, qhi, h1, h2, h3, h4, hss2, hs1]
  constructor
  · by_contra! hlt
    have hsmall := pow_le_pow_left₀ hs hs1 7
    have hmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 1+s^7 by positivity)
    norm_num at hsmall
    nlinarith only [hlow, hsmall, hmul]
  · by_contra! hlt
    have hmul := mul_nonneg (show 0 ≤ s^7 by positivity) (show 0 ≤ z by linarith)
    nlinarith only [hhigh, hlt, hmul]

private theorem second_ne_zero {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 ≤ h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ first n h) : second n h ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := hd
  have hnq : (1000000:ℚ) ≤ n := by exact_mod_cast hn
  have hhq : (0:ℚ) ≤ h := by exact_mod_cast hh
  have hhnq : (h:ℚ) ≤ n := by exact_mod_cast hhn
  have hn0 : (0:ℚ) < n := by linarith
  have hnz := hn0.ne'
  have hqz : second (n:ℚ) (h:ℚ) = 0 := by
    unfold second at hz ⊢
    exact_mod_cast hz
  have hqk : first (n:ℚ) (h:ℚ) = ((n:ℚ)^7+1)*(k:ℚ) := by
    unfold first at hk ⊢
    exact_mod_cast hk
  let r : ℚ := h/n
  let s : ℚ := 1/n
  let t : ℚ := (h:ℚ)^3/(n:ℚ)^2
  have hr0 : 0 ≤ r := div_nonneg hhq hn0.le
  have hr1 : r ≤ 1 := (div_le_one hn0).mpr hhnq
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1/1000000 := by
    dsimp [s]
    exact one_div_le_one_div_of_le (by norm_num) hnq
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hrst : r^3 = t*s := by dsimp [r,s,t]; field_simp
  have hp : P t+(938*r*s^2+378*r^4*s-1351*r^2*s^4) = 0 := calc
    _ = second (n:ℚ) (h:ℚ)/(n:ℚ)^6 := by dsimp [P,t,r,s,second]; field_simp; ring
    _ = 0 := by rw [hqz, zero_div]
  have hq : Q t+(70*r*s^2+126*r^4*s-18*r^7-161*r^2*s^4) = (1+s^7)*(k:ℚ) := calc
    _ = first (n:ℚ) (h:ℚ)/(n:ℚ)^7 := by dsimp [Q,t,r,s,first]; field_simp; ring
    _ = _ := by rw [hqk]; dsimp [s]; field_simp
  obtain ⟨hlo,hhi⟩ := no_zero_scaled ht0 hr0 hr1 hs0 hs1 hrst hp hq
  have hl : 4841 < k := by exact_mod_cast hlo
  have hu : k < 4842 := by exact_mod_cast hhi
  omega

private theorem second_abs_le {n h : ℤ} (hn : 1 ≤ n) (hh : 0 ≤ h) (hhn : h ≤ n) :
    |second n h| ≤ 2779 * max (n^6) (h^9) := by
  let M := max (n^6) (h^9)
  have hn0 : 0 ≤ n := by omega
  have hn6 : n^6 ≤ M := le_max_left _ _
  have hh9 : h^9 ≤ M := le_max_right _ _
  have h2 : h^2 ≤ M := ((pow_le_pow_left₀ hh hhn 2).trans (pow_le_pow_right₀ hn (by decide))).trans hn6
  have h4 : n*h^4 ≤ M := by
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhn 4) hn0
    have h5 : n^5 ≤ n^6 := pow_le_pow_right₀ hn (by decide)
    exact (show n*h^4 ≤ n^6 by nlinarith only [hmul,h5]).trans hn6
  have h3 : n^3*h ≤ M := by
    have hmul := mul_le_mul_of_nonneg_left hhn (show 0 ≤ n^3 by positivity)
    have h4' : n^4 ≤ n^6 := pow_le_pow_right₀ hn (by decide)
    exact (show n^3*h ≤ n^6 by nlinarith only [hmul,h4']).trans hn6
  have h56 : n^2*h^6 ≤ M ∧ n^4*h^3 ≤ M := by
    by_cases hc : h^3 ≤ n^2
    · have hc2 := pow_le_pow_left₀ (show 0 ≤ h^3 by positivity) hc 2
      have hmul1 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg n)
      have hmul2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ n^4 by positivity)
      exact ⟨(show n^2*h^6 ≤ n^6 by nlinarith only [hmul1]).trans hn6,
        (show n^4*h^3 ≤ n^6 by nlinarith only [hmul2]).trans hn6⟩
    · have hc' := le_of_not_ge hc
      have hc2 := pow_le_pow_left₀ (sq_nonneg n) hc' 2
      have hmul1 := mul_le_mul_of_nonneg_right hc' (show 0 ≤ h^6 by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ h^3 by positivity)
      exact ⟨(show n^2*h^6 ≤ h^9 by nlinarith only [hmul1]).trans hh9,
        (show n^4*h^3 ≤ h^9 by nlinarith only [hmul2]).trans hh9⟩
  have b2 : 0 ≤ h^2 := by positivity
  have b9 : 0 ≤ h^9 := by positivity
  have b4 : 0 ≤ n*h^4 := by positivity
  have b6 : 0 ≤ n^2*h^6 := by positivity
  have b3 : 0 ≤ n^3*h := by positivity
  have b43 : 0 ≤ n^4*h^3 := by positivity
  have bn6 : 0 ≤ n^6 := by positivity
  change |second n h| ≤ 2779*M
  unfold second
  exact abs_le.mpr ⟨by nlinarith only [h2,h56.2,hn6,b9,b4,b6,b3],
    by nlinarith only [hh9,h4,h56.1,h3,b2,b43,bn6,hn6]⟩

private def phi {R : Type*} [CommRing R] (n : R) : R :=
  n^6-n^5+n^4-n^3+n^2-n+1

private theorem phi_odd (n : ℤ) : Odd (phi n) := by
  apply Int.not_even_iff_odd.mp
  intro hev
  have hz : ∀ x : ZMod 2, phi x ≠ 0 := by decide
  apply hz n
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi n) 2).mpr (even_iff_two_dvd.mp hev)
  simpa [phi] using h

private theorem second_even (n h : ℤ) : Even (second n h) := by
  apply even_iff_two_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hz : ∀ x y : ZMod 2, second x y = 0 := by decide
  simpa [second] using hz n h

private theorem dvd_gcd_times {N h v : ℤ} (hv : N ∣ h*v) : N ∣ ↑(Int.gcd N h)*v := by
  rw [Int.gcd_eq_gcd_ab]
  have he : (N*Int.gcdA N h+h*Int.gcdB N h)*v =
      N*(Int.gcdA N h*v)+(h*v)*Int.gcdB N h := by ring
  rw [he]
  exact dvd_add (dvd_mul_right N (Int.gcdA N h*v)) (hv.mul_right (Int.gcdB N h))

private theorem twice_dvd_gcd_second {n h : ℤ} (hN : 0 < n^7+1)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hT : n^7+1 ∣ h*second n h) :
    2*(n^7+1) ∣ ↑(Int.gcd (n^7+1) h)*second n h := by
  let N := n^7+1
  let d : ℤ := Int.gcd N h
  let m := n^3-h
  have hdpos : 0 < d := by
    have h := Int.gcd_pos_of_ne_zero_left h hN.ne'
    dsimp [d,N]
    exact_mod_cast h
  have hfc (x : ℤ) : x^7+1 = (x+1)*phi x := by unfold phi; ring
  have hhphi : N ∣ h*(phi n*phi m) := by
    have he : h*(phi n*phi m) = N*((n^2-n+1)*phi m)-(m^7+1)*phi n := by
      dsimp [N, m]
      rw [hfc n, hfc (n^3-h)]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_right N _) (hd.mul_right (phi n))
  obtain ⟨q,hq⟩ : d ∣ N := Int.gcd_dvd_left _ _
  have hcancel {v : ℤ} (hvd : N ∣ d*v) : q ∣ v := by
    obtain ⟨k,hk⟩ := hvd
    refine ⟨k, mul_left_cancel₀ hdpos.ne' ?_⟩
    rw [hk, hq, mul_assoc]
  obtain ⟨c,hc⟩ := hcancel (dvd_gcd_times hhphi)
  have hqodd : Odd q := by
    have hab := (phi_odd n).mul (phi_odd m)
    rw [hc] at hab
    exact (Int.odd_mul.mp hab).1
  obtain ⟨k,hk⟩ := hcancel (dvd_gcd_times hT)
  have hke : Even k := by
    have h := second_even n h
    rw [hk] at h
    exact (Int.even_mul.mp h).resolve_left (Int.not_even_iff_odd.mpr hqodd)
  obtain ⟨j,hj⟩ := hke
  refine ⟨j,?_⟩
  change d*second n h = 2*N*j
  rw [hk,hj,hq]
  ring

private theorem gcd_second_size {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) :
    2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) * |second n h| := by
  obtain ⟨hS,hT⟩ := dvd_remainders n h hd
  have hv := second_ne_zero hn hh.le hhn hS
  let N := n^7+1
  let d : ℤ := Int.gcd N h
  have hN0 : 0 < N := by dsimp [N]; positivity
  have hd0 : 0 ≤ d := by positivity
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne hd0 ?_
    intro hz
    have hg : d ∣ N := Int.gcd_dvd_left _ _
    rw [← hz, zero_dvd_iff] at hg
    omega
  have hdiv : 2*N ∣ d*second n h := twice_dvd_gcd_second hN0 hd hT
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    intro hkz
    rw [hkz, mul_zero] at hk
    exact (mul_ne_zero hdpos.ne' hv) hk
  have habs := congrArg (fun a : ℤ => |a|) hk
  rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_pos (show 0 < 2*N by positivity)] at habs
  calc
    2*N ≤ (2*N)*|k| := le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
    _ = d*|second n h| := habs.symm

/-- Sign-sensitive bound before replacing individual monomials by their maximum. -/
theorem exact_gap_size {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) : 2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) *
      max (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h) (1050*n^4*h^3+378*n^6+1351*h^2) := by
  apply (gcd_second_size hn hh hhn hd).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply abs_le.mpr
  have hp : 0 ≤ h^9+30*n^2*h^6+378*n*h^4+938*n^3*h := by positivity
  have hm : 0 ≤ 1050*n^4*h^3+378*n^6+1351*h^2 := by positivity
  have hb1 := le_max_left (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h)
    (1050*n^4*h^3+378*n^6+1351*h^2)
  have hb2 := le_max_right (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h)
    (1050*n^4*h^3+378*n^6+1351*h^2)
  unfold second
  exact ⟨by nlinarith only [hp,hb2],by nlinarith only [hm,hb1]⟩

/-- A near-cube candidate must have a large gap or a large common divisor with the original modulus. -/
theorem gap_or_gcd_large {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) h) * max (n^6) (h^9) := by
  calc
    2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) * |second n h| := gcd_second_size hn hh hhn hd
    _ ≤ ↑(Int.gcd (n^7+1) h) * (2779*max (n^6) (h^9)) :=
      mul_le_mul_of_nonneg_left (second_abs_le (by omega) hh.le hhn) (by positivity)
    _ = _ := by ring

/-- Below the common-divisor cutoff, only the ninth power can meet the size bound. -/
theorem ninth_power_gap {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hg : 2779 * ↑(Int.gcd (n^7+1) h) < 2*n) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) h) * h^9 := by
  have hb := gap_or_gcd_large hn hh hhn hd
  have hmax : n^6 ≤ h^9 := by
    by_contra! hsmall
    rw [max_eq_left hsmall.le] at hb
    have hmul := mul_lt_mul_of_pos_right hg (show 0 < n^6 by positivity)
    nlinarith only [hb,hmul]
  rwa [max_eq_right hmax] at hb

/-- Direct formulation for a candidate below the cube. -/
theorem ninth_power_gap_of_candidate {n m : ℤ} (hn : 1000000 ≤ n) (hm : m < n^3)
    (hd : n^7+1 ∣ m^7+1) (hg : 2779 * ↑(Int.gcd (n^7+1) (n^3-m)) < 2*n) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) (n^3-m)) * (n^3-m)^9 := by
  let h := n^3-m
  have hh : 0 < h := sub_pos.mpr hm
  by_cases hhn : h ≤ n
  · have he : n^3-h = m := by dsimp [h]; ring
    exact ninth_power_gap hn hh hhn (he.symm ▸ hd) hg
  · have hnh : n < h := lt_of_not_ge hhn
    have hn7 : n^7 < h^7 := pow_lt_pow_left₀ hnh (by omega) (by decide)
    have hh9 : h^7 ≤ h^9 := pow_le_pow_right₀ (by omega) (by decide)
    have hN0 : 0 < n^7+1 := by positivity
    have hg0 : 0 < Int.gcd (n^7+1) h := Int.gcd_pos_of_ne_zero_left _ hN0.ne'
    have hg1 : (1:ℤ) ≤ (↑(Int.gcd (n^7+1) h) : ℤ) := by exact_mod_cast hg0
    change 2*(n^7+1) ≤ 2779*↑(Int.gcd (n^7+1) h)*h^9
    exact (show 2*(n^7+1) ≤ 2*h^9 by omega).trans
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))


end LittleMimir.A066023.CubeGCD
namespace LittleMimir.A066023.CubeGCD

private theorem fifth_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (htenth : h^10 ≤ n^7) : 2000*h^4 ≤ n^3 := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n^3 by positivity) (by decide : 5 ≠ 0)
  have hhh := pow_le_pow_left₀ (show 0 ≤ h^10 by positivity) htenth 2
  have ha : (2000:ℤ)^5 ≤ n := by norm_num; omega
  apply (not_lt_of_ge _ ) hpow
  calc
    (2000*h^4)^5 = 2000^5*(h^10)^2 := by ring
    _ ≤ 2000^5*(n^7)^2 := mul_le_mul_of_nonneg_left hhh (by positivity)
    _ ≤ n*(n^7)^2 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (n^3)^5 := by ring

private theorem seventh_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (htenth : h^10 ≤ n^7) : 50*h^7 ≤ n^5 := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n^5 by positivity) (by decide : 10 ≠ 0)
  have hhh := pow_le_pow_left₀ (show 0 ≤ h^10 by positivity) htenth 7
  have ha : (50:ℤ)^10 ≤ n := by norm_num; omega
  apply (not_lt_of_ge _ ) hpow
  calc
    (50*h^7)^10 = 50^10*(h^10)^7 := by ring
    _ ≤ 50^10*(n^7)^7 := mul_le_mul_of_nonneg_left hhh (by positivity)
    _ ≤ n*(n^7)^7 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (n^5)^10 := by ring

private theorem linear_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (htenth : h^10 ≤ n^7) : 1000*h ≤ n := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n by omega) (by decide : 10 ≠ 0)
  have hc := pow_le_pow_left₀ (show (0:ℤ) ≤ 10000000000 by norm_num)
    (show 10000000000 ≤ n by omega) 3
  have ha : (1000:ℤ)^10 ≤ n^3 := by norm_num at hc ⊢; exact hc
  apply (not_lt_of_ge _) hpow
  calc
    (1000*h)^10 = 1000^10*h^10 := by ring
    _ ≤ 1000^10*n^7 := mul_le_mul_of_nonneg_left htenth (by positivity)
    _ ≤ n^3*n^7 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = n^10 := by ring

/-- An effective constant at the universal near-cube exponent. -/
theorem effective_tenth_power_gap {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (hd : n^7+1 ∣ (n^3-h)^7+1) : n^7 < h^10 := by
  by_contra! htenth
  have hn0 : 0 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlin := linear_aux_bound hn htenth
  have hhn : h ≤ n := by omega
  have hfifth := fifth_aux_bound hn hh htenth
  have hseventh := seventh_aux_bound hn hh htenth
  have hG := exact_gap_size (by omega : 1000000 ≤ n) hh hhn hd
  let pos := h^9+30*n^2*h^6+378*n*h^4+938*n^3*h
  let neg := 1050*n^4*h^3+378*n^6+1351*h^2
  have hmax : 0 ≤ max pos neg := by
    have hpos : 0 ≤ pos := by dsimp [pos]; positivity
    exact le_trans hpos (le_max_left _ _)
  have hgcd : (↑(Int.gcd (n^7+1) h) : ℤ) ≤ h := by
    exact Int.le_of_dvd hh (Int.gcd_dvd_right _ _)
  have hbound : 2*(n^7+1) ≤ max pos neg*h := by
    exact hG.trans (by simpa only [mul_comm h] using
      (mul_le_mul_of_nonneg_right hgcd hmax))
  rw [max_mul_of_nonneg _ _ hh.le] at hbound
  have hposBound : pos*h < 2*(n^7+1) := by
    dsimp [pos]
    have h1 := mul_le_mul_of_nonneg_left hseventh (show 0 ≤ n^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hhn 5) hn0
    have h3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hhn 2) (pow_nonneg hn0 3)
    have h4 := pow_le_pow_right₀ hn1 (by decide : 5 ≤ 6)
    have h5 := mul_le_mul_of_nonneg_right (show (4000:ℤ) ≤ n by omega) (pow_nonneg hn0 6)
    nlinarith only [htenth,h1,h2,h3,h4,h5,pow_nonneg hn0 7]
  have hnegBound : neg*h < 2*(n^7+1) := by
    dsimp [neg]
    have h1 := mul_le_mul_of_nonneg_left hfifth (pow_nonneg hn0 4)
    have h2 := mul_le_mul_of_nonneg_left hlin (pow_nonneg hn0 6)
    have h3 := (pow_le_pow_left₀ hh.le hhn 3).trans
      (pow_le_pow_right₀ hn1 (by decide : 3 ≤ 6))
    have h4 := mul_le_mul_of_nonneg_right (show (4000:ℤ) ≤ n by omega) (pow_nonneg hn0 6)
    nlinarith only [h1,h2,h3,h4,pow_nonneg hn0 7]
  exact (not_lt_of_ge hbound) (max_lt hposBound hnegBound)

/-- Near-cube bounds against the actual original modulus. -/
theorem effective_tenth_power_gap_of_candidate {n m : ℤ}
    (hn : 100000000000000000 ≤ n) (hm : m < n^3)
    (hd : n^7+1 ∣ m^7+1) : n^7 < (n^3-m)^10 := by
  have he : n^3-(n^3-m) = m := by ring
  exact effective_tenth_power_gap hn (sub_pos.mpr hm) (he.symm ▸ hd)

end LittleMimir.A066023.CubeGCD


namespace Geespe.A066023
open LittleMimir.A066023.CubeGCD

-- The auxiliary polynomial has leading term 101544619141929670 n^12 h^11.
private def aux (n h : ℤ) : ℤ :=
  101544619141929670*n^12*h^11 - 1233643871851607265*n^14*h^8 + 631396530*n*h^24 -
    4829349382130975604*n^16*h^5 - 342721497910*n^3*h^21 + 7243485739092369242*n^18*h^2 +
    15451177730450*n^5*h^18 - 1707445389735372*n^7*h^15 - 59744576406871020*n^9*h^12 +
    1011577962507751100*n^11*h^9 + 4903369476087236532*n^13*h^6 + 60200740190*h^22 -
    6595506626414772234*n^15*h^3 - 6099252779620*n^2*h^19 + 768321668708160*n^4*h^16 +
    19309317393959950*n^6*h^13 - 71979116127022104*n^8*h^10 - 4400603437815346902*n^10*h^7 -
    2166796946856117520*n^12*h^4 + 4916666721229886875*n^14*h - 80462182909500*n*h^17 -
    9118737440906520*n^3*h^14 + 58635624819402400*n^5*h^11 + 237336431219743674*n^7*h^8 -
    5771634007094614120*n^9*h^5 + 14641746762659530136*n^11*h^2 + 1519611557583378*h^15 -
    27641624499375460*n^2*h^12 + 1052934334823162890*n^4*h^9 + 4911082496517581412*n^6*h^6 -
    13980966626923248022*n^8*h^3 - 118621425320318914*n*h^10 - 4417763147913808182*n^3*h^7 -
    2167374809595535050*n^5*h^4 + 9833333442459773750*n^7*h + 1500749756556807309*h^8 -
    939710691442448506*n^2*h^5 + 7398261023567160894*n^4*h^2 - 7385527471767008438*n*h^3 +
    4916666721229886875*h

private def c3 (n h : ℤ) : ℤ :=
  13259327130*n^4*h^2 + 631396530*n*h^3 - 196709208550*n^3 - 85651858240*h

private def c2 (n h : ℤ) : ℤ :=
  618768599400*n^6*h^6 + 30938429970*n^3*h^7 - 74038259583540*n^5*h^4 + 145852598430*h^8 -
    3377469396910*n^2*h^5 + 1184178489844490*n^4*h^2 + 322451693236400*n*h^3 -
    3158679274995748*n^3 - 2827824290571042*h

private def c1 (n h : ℤ) : ℤ :=
  -21873469988790*n^5*h^11 - 3898242176220*n^2*h^12 + 1810188713530750*n^4*h^9 -
    29606088018596950*n^6*h^6 - 376412421915950*n*h^10 - 35053577179789840*n^3*h^7 -
    57468777988918520*n^5*h^4 + 2151715172919620*h^8 + 140289992659455240*n^2*h^5 +
    693915897997867608*n^4*h^2 + 113013453248836994*n*h^3 - 702380960175698125*n^3 -
    1050248448588928533*h

private def c0 (n h : ℤ) : ℤ :=
  186465917429190*n^4*h^16 - 25771712165010*n*h^17 - 5219072116294260*n^3*h^14 +
    621727848390535950*n^5*h^11 + 2195720675234800*h^15 - 39606641202806720*n^2*h^12 +
    170631257116395670*n^4*h^9 - 305217480141827652*n*h^10 - 16376398471437189318*n^3*h^7 +
    2550998205145735842*h^8 + 39439338039537456545*n^2*h^5 - 29440744892134507631*n*h^3 +
    4916666721229886875*h

private def rem7 (n h : ℤ) : ℤ :=
  h^7 - 7*n^3*h^6 + 21*n^6*h^5 + 35*n^2*h^4 - 35*n^5*h^3 - 21*n*h^2 + 7*n^4*h

private theorem rem_dvd {n h : ℤ} (hd : n^7+1 ∣ (n^3-h)^7+1) : n^7+1 ∣ rem7 n h := by
  have eq : rem7 n h = (n^7+1) * (1-n^7+n^14+7*n^4*(1-n^7)*h+21*n*(n^7-1)*h^2-
            35*n^5*h^3+35*n^2*h^4) - ((n^3-h)^7+1) := by unfold rem7; ring
  rw [eq]
  exact dvd_sub (dvd_mul_right _ _) hd

set_option maxHeartbeats 8000000 in
private theorem certificate (n h : ℤ) : aux n h =
    c3 n h * (rem7 n h)^3 + c2 n h * (rem7 n h)^2 * (n^7+1) +
    c1 n h * rem7 n h * (n^7+1)^2 + c0 n h * (n^7+1)^3 := by
  unfold aux c3 c2 c1 c0 rem7
  ring

private theorem aux_dvd {n h : ℤ} (hd : n^7+1 ∣ (n^3-h)^7+1) :
    (n^7+1)^3 ∣ aux n h := by
  obtain ⟨v, hv⟩ := rem_dvd hd
  refine ⟨c3 n h * v^3 + c2 n h * v^2 + c1 n h * v + c0 n h, ?_⟩
  rw [certificate, hv]
  ring

private theorem scales {n h : ℤ} (hn : 100000000000000000 ≤ n) (hh : 0 < h)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hu : h^11 ≤ n^9) :
    50*n^2 ≤ h^3 ∧ h ≤ n ∧ h^13 ≤ n^11 ∧ 1000000 ≤ h := by
  have hp : 0 < n := by omega
  have h1 : 1 ≤ n := by omega
  have hl : 50*n^2 ≤ h^3 := by
    have hw := effective_tenth_power_gap hn hh hd
    by_contra! hb
    have haz := pow_le_pow_left₀ (by positivity : 0 ≤ h^3) hb.le 10
    have hzt := pow_le_pow_left₀ (by positivity : 0 ≤ n^7) hw.le 3
    have hv : (50:ℤ)^10 < n := by norm_num; omega
    have hlt := mul_lt_mul_of_pos_right hv (show 0 < n^20 by positivity)
    linarith only [haz, hzt, hlt]
  have he : h ≤ n := by
    by_contra! hb
    have ha := pow_lt_pow_left₀ hb hp.le (by decide : 11 ≠ 0)
    exact (not_lt_of_ge ((hu.trans (pow_le_pow_right₀ h1 (by decide : 9 ≤ 11))))) ha
  refine ⟨hl, he, ?_, ?_⟩
  · calc
      h^13 = h^11*h^2 := by ring
      _ ≤ n^9*n^2 := mul_le_mul hu (pow_le_pow_left₀ hh.le he 2) (by positivity) (by positivity)
      _ = n^11 := by ring
  · by_contra! hb
    have hu' := pow_le_pow_left₀ hh.le hb.le 3
    have hn' := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 100000000000000000) hn 2
    linarith only [hl, hu', hn']

-- Bound every monomial by walking toward n^12 h^11 along one of
-- three steps. The moves multiply by nh^2, h^3/n^2 or n^11/h^13.
set_option maxHeartbeats 12000000 in
private theorem aux_size {n h : ℤ} (hn : 100000000000000000 ≤ n) (hh : 0 < h)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hu : h^11 ≤ n^9) :
    0 < aux n h ∧ aux n h < 102000000000000000 * n^12 * h^11 := by
  obtain ⟨hL, _, hU, hh'⟩ := scales hn hh hd hu
  have hp : 0 < n := by omega
  have hM : 100000000000000000 ≤ n*h^2 :=
    hn.trans (le_mul_of_one_le_right hp.le (one_le_pow₀ (by omega)))
  have t1 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^12*h^8 by positivity)
  have z1 : 0 ≤ n^14*h^8 := by positivity
  have t2 := mul_le_mul_of_nonneg_right hU (show 0 ≤ n*h^11 by positivity)
  have z2 : 0 ≤ n*h^24 := by positivity
  have t3 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^14*h^5 by positivity)
  have z3 : 0 ≤ n^16*h^5 := by positivity
  have t4 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n*h^21 by positivity)
  have z4 : 0 ≤ n^3*h^21 := by positivity
  have t5 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^16*h^2 by positivity)
  have z5 : 0 ≤ n^18*h^2 := by positivity
  have t6 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^3*h^18 by positivity)
  have z6 : 0 ≤ n^5*h^18 := by positivity
  have t7 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^5*h^15 by positivity)
  have z7 : 0 ≤ n^7*h^15 := by positivity
  have t8 := mul_le_mul_of_nonneg_right hL (show 0 ≤ n^7*h^12 by positivity)
  have z8 : 0 ≤ n^9*h^12 := by positivity
  have t9 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^11*h^9 by positivity)
  have z9 : 0 ≤ n^11*h^9 := by positivity
  have t10 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^13*h^6 by positivity)
  have z10 : 0 ≤ n^13*h^6 := by positivity
  have t11 := mul_le_mul_of_nonneg_right hM (show 0 ≤ h^22 by positivity)
  have z11 : 0 ≤ h^22 := by positivity
  have t12 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^15*h^3 by positivity)
  have z12 : 0 ≤ n^15*h^3 := by positivity
  have t13 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^2*h^19 by positivity)
  have z13 : 0 ≤ n^2*h^19 := by positivity
  have t14 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^4*h^16 by positivity)
  have z14 : 0 ≤ n^4*h^16 := by positivity
  have t15 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^6*h^13 by positivity)
  have z15 : 0 ≤ n^6*h^13 := by positivity
  have t16 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^8*h^10 by positivity)
  have z16 : 0 ≤ n^8*h^10 := by positivity
  have t17 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^10*h^7 by positivity)
  have z17 : 0 ≤ n^10*h^7 := by positivity
  have t18 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^12*h^4 by positivity)
  have z18 : 0 ≤ n^12*h^4 := by positivity
  have t19 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^14*h by positivity)
  have z19 : 0 ≤ n^14*h := by positivity
  have t20 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n*h^17 by positivity)
  have z20 : 0 ≤ n*h^17 := by positivity
  have t21 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^3*h^14 by positivity)
  have z21 : 0 ≤ n^3*h^14 := by positivity
  have t22 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^5*h^11 by positivity)
  have z22 : 0 ≤ n^5*h^11 := by positivity
  have t23 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^7*h^8 by positivity)
  have z23 : 0 ≤ n^7*h^8 := by positivity
  have t24 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^9*h^5 by positivity)
  have z24 : 0 ≤ n^9*h^5 := by positivity
  have t25 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^11*h^2 by positivity)
  have z25 : 0 ≤ n^11*h^2 := by positivity
  have t26 := mul_le_mul_of_nonneg_right hM (show 0 ≤ h^15 by positivity)
  have z26 : 0 ≤ h^15 := by positivity
  have t27 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^2*h^12 by positivity)
  have z27 : 0 ≤ n^2*h^12 := by positivity
  have t28 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^4*h^9 by positivity)
  have z28 : 0 ≤ n^4*h^9 := by positivity
  have t29 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^6*h^6 by positivity)
  have z29 : 0 ≤ n^6*h^6 := by positivity
  have t30 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^8*h^3 by positivity)
  have z30 : 0 ≤ n^8*h^3 := by positivity
  have t31 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n*h^10 by positivity)
  have z31 : 0 ≤ n*h^10 := by positivity
  have t32 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^3*h^7 by positivity)
  have z32 : 0 ≤ n^3*h^7 := by positivity
  have t33 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^5*h^4 by positivity)
  have z33 : 0 ≤ n^5*h^4 := by positivity
  have t34 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^7*h by positivity)
  have z34 : 0 ≤ n^7*h := by positivity
  have t35 := mul_le_mul_of_nonneg_right hM (show 0 ≤ h^8 by positivity)
  have z35 : 0 ≤ h^8 := by positivity
  have t36 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^2*h^5 by positivity)
  have z36 : 0 ≤ n^2*h^5 := by positivity
  have t37 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n^4*h^2 by positivity)
  have z37 : 0 ≤ n^4*h^2 := by positivity
  have t38 := mul_le_mul_of_nonneg_right hM (show 0 ≤ n*h^3 by positivity)
  have z38 : 0 ≤ n*h^3 := by positivity
  have t39 := mul_le_mul_of_nonneg_right hM (show 0 ≤ h by positivity)
  have z39 : 0 ≤ h := by positivity
  have zp : 0 < n^12*h^11 := by positivity
  unfold aux
  constructor
  · linarith only [zp, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
      t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36,
      t37, t38, t39, z2, z5, z6, z9, z10, z11, z14, z15, z19, z22, z23, z25, z26, z28, z29, z34,
      z35, z37, z39]
  · linarith only [zp, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
      t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36,
      t37, t38, t39, z1, z3, z4, z7, z8, z12, z13, z16, z17, z18, z20, z21, z24, z27, z30, z31, z32,
      z33, z36, z38]

/-- An effective gap with no hypothesis on the number of prime divisors. -/
theorem eleventh_power_gap {n h : ℤ} (hn : 100000000000000000 ≤ n) (hh : 0 < h)
    (hd : n^7+1 ∣ (n^3-h)^7+1) : n^9 < 102000000000000000 * h^11 := by
  by_contra! hb
  have hp : 0 < n := by omega
  have hu : h^11 ≤ n^9 := le_trans
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℤ) ≤ 102000000000000000)) hb
  obtain ⟨ha, hz⟩ := aux_size hn hh hd hu
  have he := Int.le_of_dvd ha (aux_dvd hd)
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ n^12 by positivity)
  have hc : (n^7)^3 ≤ (n^7+1)^3 :=
    pow_le_pow_left₀ (by positivity) (by omega) 3
  linarith only [he, hz, hm, hc]

theorem candidate_gap {n m : ℤ} (hn : 100000000000000000 ≤ n) (hm : m < n^3)
    (hd : n^7+1 ∣ m^7+1) : n^9 < 102000000000000000 * (n^3-m)^11 := by
  apply eleventh_power_gap hn (sub_pos.mpr hm)
  rwa [sub_sub_cancel]

#print axioms candidate_gap

end Geespe.A066023
