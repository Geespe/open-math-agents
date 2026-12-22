import OMAStatements.S_oeis_a066023

/-!
This file concerns the integer quotient q = t^7 + d, for d > 0.
An order r certificate is a rational lower approximation A/B to the
seventh root of q, with an upper bound on the error in seventh powers.
The induction is independent of how the approximations are constructed.
-/

namespace Geespe.Seventh

def Row (t d : ℤ) (r : ℕ) : Prop :=
  ∃ A B : ℤ, 0 < B ∧ t*B ≤ A ∧ B ≤ (42*t^7)^r ∧
    0 < (t^7+d)*B^7 - A^7 ∧
    ((t^7+d)*B^7 - A^7)*(t^7)^r ≤ 2*d*(3*d^2)^r*B^6

private lemma next_seven {x y : ℤ} (hx : 0 ≤ x) (h : x < y) :
    x^7 + 7*x^6 ≤ y^7 := by
  have he : x+1 ≤ y := by omega
  calc
    _ ≤ (x+1)^7 := by
      have h0 : 0 ≤ 21*x^5+35*x^4+35*x^3+21*x^2+7*x+1 := by positivity
      linarith only [h0]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he 7

private lemma row_forces {n m t d : ℤ} {r : ℕ}
    (hn : 1 < n) (hm : n < m) (ht : 2 ≤ t) (hd : 0 < d)
    (he : m^7+1 = (t^7+d)*(n^7+1))
    (hs : (t^7+d-1)*(42*t^7)^r ≤ n^6*t^6)
    (hr : Row t d r) :
    t^6*(t^7)^r < n*d*(3*d^2)^r := by
  obtain ⟨A,B,hB,hBA,hBr,hE,hR⟩ := hr
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have ht0 : 0 < t := by omega
  have hp : 0 < t^7+d-1 := by
    have : 0 < t^7 := by positivity
    omega
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hBA
  have eq : (m*B)^7 = (n*A)^7 + n^7*((t^7+d)*B^7-A^7) + (t^7+d-1)*B^7 := by
    linear_combination B^7 * he
  have hl : n*A < m*B := by
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ m*B by positivity) h 7
    have h1 := mul_pos (show 0 < n^7 by positivity) hE
    have h2 := mul_pos hp (show 0 < B^7 by positivity)
    linarith only [hh, eq, h1, h2]
  have hc := next_seven (show 0 ≤ n*A by positivity) hl
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ t*B by positivity) hBA 6)
    (show 0 ≤ n^6 by positivity)
  have hb := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hBr hp.le).trans hs)
    (show 0 ≤ B^6 by positivity)
  have hi : 6*n^6*t^6*B^6 ≤ n^7*((t^7+d)*B^7-A^7) := by
    linarith only [ha,hb,hc,eq]
  by_contra! hw
  have h1 := mul_le_mul_of_nonneg_right hi (show 0 ≤ (t^7)^r by positivity)
  have h2 := mul_le_mul_of_nonneg_left hR (show 0 ≤ n^7 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hw (show 0 ≤ n^6*B^6 by positivity)
  have h4 : 0 < n^6*t^6*B^6*(t^7)^r := by positivity
  linarith only [h1,h2,h3,h4]

structure Data (n m t d : ℤ) : Prop where
  base : 1 < n
  lower : n < m
  root : 2 ≤ t
  shift : 0 < d
  equation : m^7+1 = (t^7+d)*(n^7+1)
  first : t^7+d-1 ≤ n^6*t^6
  small : (t^7+d-1)*(42*t^7)*d^6 ≤ t^36
  growth : (42*t^7)*(3*d^2)^6 ≤ (t^7)^6

private lemma advance {n m t d : ℤ} (h : Data n m t d) {r : ℕ}
    (hl : t^6*(t^7)^r < n*d*(3*d^2)^r) :
    (t^7+d-1)*(42*t^7)^(r+1) ≤ n^6*t^6 := by
  have hn : 0 < n := by have := h.base; omega
  have ht : 0 < t := by have := h.root; omega
  have hd := h.shift
  have hq : 0 ≤ t^7+d-1 := by
    have : 0 < t^7 := by positivity
    omega
  have hh := mul_le_mul h.small
    (pow_le_pow_left₀ (by positivity) h.growth r) (by positivity) (by positivity)
  have hh' := pow_le_pow_left₀ (by positivity) hl.le 6
  have hstep : (t^7+d-1)*(42*t^7)^(r+1) * (d^6*((3*d^2)^r)^6) ≤
      n^6 * (d^6*((3*d^2)^r)^6) := by
    rw [mul_pow (42*t^7) ((3*d^2)^6), ← pow_mul, ← pow_mul, Nat.mul_comm 6 r, pow_mul, pow_mul] at hh
    rw [pow_succ (42*t^7) r]
    linarith only [hh, hh']
  have hh1 := le_of_mul_le_mul_right hstep (by positivity)
  exact hh1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by omega)))

theorem finite_rows {n m t d : ℤ} (h : Data n m t d) (r : ℕ)
    (rows : ∀ i : ℕ, i ≤ r → Row t d i) :
    t^6*(t^7)^r < n*d*(3*d^2)^r := by
  induction r with
  | zero =>
    apply row_forces h.base h.lower h.root h.shift h.equation _ (rows 0 le_rfl)
    simpa using h.first
  | succ r ih =>
    exact row_forces h.base h.lower h.root h.shift h.equation
      (advance h (ih fun i hi => rows i (by omega))) (rows _ le_rfl)

theorem all_rows_exclude {n m t d : ℤ} (h : Data n m t d)
    (sep : 2*(3*d^2) ≤ t^7) (rows : ∀ r : ℕ, Row t d r) : False := by
  have ht : 0 < t := by have := h.root; omega
  have hd := h.shift
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (n*d) (by decide : (1:ℤ) < 2)
  have hl := finite_rows h r (fun i _ => rows i)
  have hu := pow_le_pow_left₀ (by positivity) sep r
  have hu' := hu.trans (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ t^6 from one_le_pow₀ (by omega)))
  have hw := mul_lt_mul_of_pos_right hr (show 0 < (3*d^2)^r by positivity)
  rw [mul_pow] at hu'
  exact (not_lt_of_ge hu') (hl.trans hw)

theorem zero_row {t d : ℤ} (hd : 0 < d) : Row t d 0 := by
  refine ⟨t,1,by decide,by simp,by simp,?_,?_⟩ <;> simp <;> omega


set_option maxHeartbeats 4000000 in
theorem row1 {t d : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (h : 32*d ≤ t^7) :
    Row t d 1 := by
  let w := t^7-32*d
  have hw : 0 ≤ w := by dsimp [w]; omega
  have he : t^7 = w+32*d := by dsimp [w]; ring
  have ht' : 0 < t := by omega
  let a : ℤ := 14*w + 456*d
  let b : ℤ := 14*w + 454*d
  refine ⟨t*a,b,by dsimp [b]; positivity,?_,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ ht'.le
    rw [← sub_nonneg]
    have eq : a-b = 2*d := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^1-b = 28*w + 890*d := by
      dsimp [b]; ring
    rw [eq]
    positivity
  · rw [mul_pow t a, he]
    have eq : (w+32*d+d)*b^7-(w+32*d)*a^7 =
      8605184*w^5*d^3 + 1398342400*w^4*d^4 + 90892343808*w^3*d^5 + 2954006881280*w^2*d^6 +
      48002750941696*w*d^7 + 312019086837120*d^8 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t a, he]
    have eq : 2*d*(3*d^2)^1*b^6-((w+32*d+d)*b^7-(w+32*d)*a^7)*(w+32*d)^1 =
      36572032*w^6*d^3 + 7116487168*w^5*d^4 + 576994402432*w^4*d^5 + 24950362038784*w^3*d^6 +
      606883357101184*w^2*d^7 + 7872867312248704*w*d^8 + 42554941493425536*d^9 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity

set_option maxHeartbeats 4000000 in
theorem row2 {t d : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (h : 32*d ≤ t^7) :
    Row t d 2 := by
  let w := t^7-32*d
  have hw : 0 ≤ w := by dsimp [w]; omega
  have he : t^7 = w+32*d := by dsimp [w]; ring
  have ht' : 0 < t := by omega
  let a : ℤ := 294*w^2 + 19131*w*d + 311196*d^2
  let b : ℤ := 294*w^2 + 19089*w*d + 309831*d^2
  refine ⟨t*a,b,by dsimp [b]; positivity,?_,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ ht'.le
    rw [← sub_nonneg]
    have eq : a-b = 42*w*d + 1365*d^2 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^2-b = 1470*w^2 + 93807*w*d + 1496505*d^2 := by
      dsimp [b]; ring
    rw [eq]
    positivity
  · rw [mul_pow t a, he]
    have eq : (w+32*d+d)*b^7-(w+32*d)*a^7 =
      1027974886952832*w^10*d^5 + 334091838259670400*w^9*d^6 + 48860504271361954080*w^8*d^7 +
      4234503010671463420800*w^7*d^8 + 240831043445314252050120*w^6*d^9 +
      9392082306934935337493400*w^5*d^10 + 254357778909397255350681150*w^4*d^11 +
      4723539585744102715343524500*w^3*d^12 + 57564616393168683303628311300*w^2*d^13 +
      415715380693855428374365290750*w*d^14 + 1350968704749494144097685932951*d^15 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t a, he]
    have eq : 2*d*(3*d^2)^2*b^6-((w+32*d+d)*b^7-(w+32*d)*a^7)*(w+32*d)^2 =
      10596048834744576*w^12*d^5 + 4128505295985181440*w^11*d^6 + 737258955197242492224*w^10*d^7 +
      79792154981171827689600*w^9*d^8 + 5829092895939376158663120*w^8*d^9 +
      302814100555613390087135568*w^7*d^10 + 11470302978350601377678003388*w^6*d^11 +
      319210358531514578897733335952*w^5*d^12 + 6477430164101674426334276304210*w^4*d^13 +
      93467975713077907172156119116930*w^3*d^14 + 910381821156772876419405026919471*w^2*d^15
      + 5373994800397809235188821435362548*w*d^16 + 14539491543230969755538815032342834*d^17 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity

set_option maxHeartbeats 4000000 in
theorem row3 {t d : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (h : 32*d ≤ t^7) :
    Row t d 3 := by
  let w := t^7-32*d
  have hw : 0 ≤ w := by dsimp [w]; omega
  have he : t^7 = w+32*d := by dsimp [w]; ring
  have ht' : 0 < t := by omega
  let a : ℤ := 6860*w^3 + 669340*w^2*d + 21768460*w*d^2 + 235975480*d^3
  let b : ℤ := 6860*w^3 + 668360*w^2*d + 21704760*w*d^2 + 234940420*d^3
  refine ⟨t*a,b,by dsimp [b]; positivity,?_,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ ht'.le
    rw [← sub_nonneg]
    have eq : a-b = 980*w^2*d + 63700*w*d^2 + 1035060*d^3 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^3-b = 67228*w^3 + 6444088*w^2*d + 205893576*w*d^2 + 2192775164*d^3 := by
      dsimp [b]; ring
    rw [eq]
    positivity
  · rw [mul_pow t a, he]
    have eq : (w+32*d+d)*b^7-(w+32*d)*a^7 =
      248283902508561920000000*w^15*d^7 + 121038402472923936000000000*w^14*d^8 +
      27536050349663314018560000000*w^13*d^9 + 3877941307603178457241600000000*w^12*d^10 +
      378091606738459007055217920000000*w^11*d^11 +
      27032818614020745318439046400000000*w^10*d^12 +
      1464228163086166955184220620800000000*w^9*d^13 +
      61181337079074400511582042784000000000*w^8*d^14 +
      1988299326858817311849525481509120000000*w^7*d^15 +
      50257069399524165607542498710124800000000*w^6*d^16 +
      979953205188932083068299721923942400000000*w^5*d^17 +
      14475602425000383347332958723857440000000000*w^4*d^18 +
      156807360437240815657331205492903960320000000*w^3*d^19 +
      1175959762506571964767838087370206131200000000*w^2*d^20 +
      5459333177190245067921333760697937283840000000*w*d^21 +
      11827435301493913242390310211940241004800000000*d^22 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t a, he]
    have eq : 2*d*(3*d^2)^3*b^6-((w+32*d+d)*b^7-(w+32*d)*a^7)*(w+32*d)^3 =
      5379513491869949824000000*w^18*d^7 + 3144975905428664127744000000*w^17*d^8 +
      868231620096758922326784000000*w^16*d^9 + 150394242346369621223481088000000*w^15*d^10
      + 18317107558186087890341410560000000*w^14*d^11 +
      1665738710649753684008802603264000000*w^13*d^12 +
      117216423501567108006125268604544000000*w^12*d^13 +
      6526174646884064306446336733393664000000*w^11*d^14 +
      291437842825817766359460069977442048000000*w^10*d^15 +
      10516846185224165955362459377946507520000000*w^9*d^16 +
      307402683081045986486447143511989653504000000*w^8*d^17 +
      7260760510289498501084768923370933339904000000*w^7*d^18 +
      137554118185075590051967930273578817313664000000*w^6*d^19 +
      2061834112667063348469407149838313703838208000000*w^5*d^20 +
      23914728205347515540941060955533881531541760000000*w^4*d^21 +
      207110194471555503407433207417917970308689408000000*w^3*d^22 +
      1261152421456334978042536379784271172161379328000000*w^2*d^23 +
      4818490608070838289144737538019789796358389248000000*w*d^24 +
      8693575119858921679722181105297979551215419776000000*d^25 := by
      dsimp [a,b]; ring
    rw [eq]
    positivity

/-- A necessary size bound for candidates whose quotient is just above a seventh power. -/
theorem quotient_size {n m t d : ℤ} (h : Data n m t d) (hd : 32*d ≤ t^7) :
    t^6*(t^7)^3 < n*d*(3*d^2)^3 := by
  apply finite_rows h
  intro i hi
  interval_cases i
  · exact zero_row h.shift
  · exact row1 h.root h.shift hd
  · exact row2 h.root h.shift hd
  · exact row3 h.root h.shift hd
private theorem input_data {n m t d : ℤ}
    (hn : 1 < n) (hm : n < m) (hu : m < n^3)
    (ht : 2 ≤ t) (hd : 0 < d) (hsize : d ≤ t^3)
    (hg : 30618*d^12 ≤ t^35)
    (he : m^7+1 = (t^7+d)*(n^7+1)) :
    Data n m t d := by
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have htn : t ≤ n^2 := by
    by_contra! hb
    have hn3 : n^3 < t*n := by
      have hi := mul_lt_mul_of_pos_right hb hn0
      linarith only [hi]
    have hz := pow_lt_pow_left₀ (hu.trans hn3) (by omega : 0 ≤ m) (by decide : 7 ≠ 0)
    have h1 := mul_pos hd (show 0 < n^7 by positivity)
    have h2 : 1 ≤ t^7 := one_le_pow₀ ht1
    linarith only [he,hz,h1,h2,hd]
  have hq : t^7+d-1 ≤ 2*t^7 := by
    have h7 := hsize.trans (pow_le_pow_right₀ ht1 (by decide : 3 ≤ 7))
    omega
  refine ⟨hn,hm,ht,hd,he,?_,?_,?_⟩
  · have h2 : 2*t ≤ n^6 := by
      have hh : (2:ℤ)^4 ≤ n^4 := pow_le_pow_left₀ (by decide) (by omega) 4
      have h4 : 2 ≤ n^4 := by omega
      have hy := mul_le_mul h4 htn ht0.le (by positivity)
      linarith only [hy]
    exact hq.trans (by linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ t^6 by positivity)])
  · have ha := mul_le_mul_of_nonneg_right hq (show 0 ≤ 42*t^7 by positivity)
    have hx : 84*d^6 ≤ t^22 := by
      by_contra! hbad
      have hs := pow_le_pow_left₀ (show 0 ≤ t^22 by positivity) hbad.le 2
      have ht35 := pow_le_pow_right₀ ht1 (by decide : 35 ≤ 44)
      have hpos : 0 < d^12 := by positivity
      linarith only [hs,ht35,hg,hpos]
    have hi := mul_le_mul_of_nonneg_right ha (show 0 ≤ d^6 by positivity)
    linarith only [hi, mul_le_mul_of_nonneg_right hx (show 0 ≤ t^14 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ t^7 by positivity)]

theorem interior_quotient {n m t d : ℤ}
    (hn : 1 < n) (hm : n < m) (hu : m < n^3)
    (ht : 2 ≤ t) (hd : 0 < d) (hsize : d ≤ t^3)
    (hg : 30618*d^12 ≤ t^35) (h32 : 32*d ≤ t^7)
    (he : m^7+1 = (t^7+d)*(n^7+1)) :
    t^27 < 27*n*d^7 := by
  have h := quotient_size (input_data hn hm hu ht hd hsize hg he) h32
  linarith only [h]


private theorem shift_bounds {t d : ℤ} (ht : 2 ≤ t) (hd : 0 < d)
    (hg : 30618*d^12 ≤ t^35) : d ≤ t^3 ∧ 32*d ≤ t^7 ∧ 2*(3*d^2) ≤ t^7 := by
  have ht1 : 1 ≤ t := by omega
  have ht0 : 0 < t := by omega
  have hd12 : 0 < d^12 := by positivity
  have hsmall : 2*d ≤ t^3 := by
    by_contra! hb
    have h1 := pow_le_pow_left₀ (show 0 ≤ t^3 by positivity) hb.le 12
    have h2 := pow_le_pow_right₀ ht1 (by decide : 35 ≤ 36)
    linarith only [h1,h2,hg,hd12]
  refine ⟨by omega, ?_, ?_⟩
  · have h4 : (2:ℤ)^4 ≤ t^4 := pow_le_pow_left₀ (by decide) ht 4
    have hlt := mul_le_mul hsmall h4 (by norm_num) (by positivity)
    linarith only [hlt]
  · have h2 := pow_le_pow_left₀ (by positivity) hsmall 2
    have hlt := mul_le_mul h2 ht (by decide) (by positivity)
    linarith only [hlt, show 0 ≤ d^2 by positivity]

/-- This specializes the abstract bound with no extra hypotheses on the shift. -/
theorem quotient_gap {n m t d : ℤ}
    (hn : 1 < n) (hm : n < m) (hu : m < n^3)
    (ht : 2 ≤ t) (hd : 0 < d) (hg : 30618*d^12 ≤ t^35)
    (he : m^7+1 = (t^7+d)*(n^7+1)) :
    t^27 < 27*n*d^7 := by
  obtain ⟨ha,hb,_⟩ := shift_bounds ht hd hg
  exact interior_quotient hn hm hu ht hd ha hg hb he

theorem quotient_exclusion_of_rows {n m t d : ℤ}
    (hn : 1 < n) (hm : n < m) (hu : m < n^3)
    (ht : 2 ≤ t) (hd : 0 < d) (hg : 30618*d^12 ≤ t^35)
    (he : m^7+1 = (t^7+d)*(n^7+1))
    (rows : ∀ r : ℕ, Row t d r) : False := by
  obtain ⟨ha,_,hc⟩ := shift_bounds ht hd hg
  exact all_rows_exclude (input_data hn hm hu ht hd ha hg he) hc rows

/-- The symmetric product equation must have very unbalanced inputs. -/
theorem product_gap {n m t : ℤ} (ht : 2 ≤ t) (htn : t ≤ n) (hm : 0 ≤ m)
    (he : m^7+1 = (t^7+1)*(n^7+1)) : t^27 < 27*n := by
  have hn1 : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have ht0 : 0 < t := by omega
  have ht7 : 0 < t^7 := by positivity
  have hn7 : 1 ≤ n^7 := one_le_pow₀ hn1.le
  have hmn : n < m := by
    by_contra! hb
    have ha := pow_le_pow_left₀ hm hb 7
    have hh : 0 < t^7*(n^7+1) := by positivity
    linarith only [ha,hh,he]
  have hu : m < n^3 := by
    by_contra! hb
    have ha := pow_le_pow_left₀ (show 0 ≤ n^3 by positivity) hb 7
    have hx := pow_le_pow_left₀ ht0.le htn 7
    have hc : t^7+1 ≤ 2*n^7 := by omega
    have hz := mul_le_mul hc (show n^7+1 ≤ 2*n^7 by omega)
      (by positivity) (by positivity)
    have hh : (2:ℤ)^7 ≤ n^7 := pow_le_pow_left₀ (by decide) (by omega) 7
    have hw := mul_le_mul_of_nonneg_right hh (show 0 ≤ n^14 by positivity)
    linarith only [ha,hz,hw,he,show 0 ≤ n^14 by positivity]
  have hg : 30618*(1:ℤ)^12 ≤ t^35 := by
    have ht35 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) ht 35
    omega
  simpa using quotient_gap hn1 hmn hu ht (by decide : (0:ℤ) < 1) hg he

#print axioms quotient_gap
#print axioms quotient_exclusion_of_rows
#print axioms product_gap


end Geespe.Seventh
