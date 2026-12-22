import OMAStatements.S_oeis_a066023

/-!
The separation of two inputs at one quotient is unconditional.
The exclusion of a third input uses the rational approximation
hypothesis from equation (6) in Quotient.md.
-/

namespace Geespe.Repeated

structure Pair (q n m : ℤ) : Prop where
  base : 1 < n
  lower : n < m
  upper : m < n^3
  equation : m^7+1 = q*(n^7+1)

variable {q n m N M K Z : ℤ}

lemma ratio (p : Pair q n m) (s : Pair q N M) :
    (M*n)^7 + (q-1)*(N^7-n^7) = (m*N)^7 := by
  linear_combination n^7*s.equation - N^7*p.equation

lemma bounds (p : Pair q n m) : 1 < q ∧ q < n^14 := by
  have hn : 0 < n := by have := p.base; omega
  have hm : 0 < m := hn.trans p.lower
  have ha := pow_lt_pow_left₀ p.lower hn.le (by decide : (7:ℕ) ≠ 0)
  have hb := pow_lt_pow_left₀ p.upper hm.le (by decide : (7:ℕ) ≠ 0)
  have hc := one_le_pow₀ (n := 14) p.base.le
  have he := p.equation
  constructor
  · by_contra! ht
    have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ n^7+1 by positivity)
    linarith only [ht',ha,he]
  · by_contra! ht
    have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ n^7+1 by positivity)
    linarith only [ht',hb,hc,he]

theorem separated (p : Pair q n m) (s : Pair q N M) (h : n < N) :
    M*n < m*N ∧ 7*n^6 < M ∧ 7*n^4 < N := by
  have hn : 0 < n := by have := p.base; omega
  have hN : 0 < N := hn.trans h
  have hM : 0 < M := hN.trans s.lower
  have hm : 0 < m := hn.trans p.lower
  have hq := (bounds p).1
  have hd : 0 < q-1 := by omega
  have hp := pow_lt_pow_left₀ h hn.le (by decide : (7:ℕ) ≠ 0)
  have he := ratio p s
  have hr : M*n < m*N := by
    by_contra! ha
    have hf := pow_le_pow_left₀ (show 0 ≤ m*N by positivity) ha 7
    have hg := mul_pos hd (sub_pos.mpr hp)
    linarith only [hf,hg,he]
  have hg : (M*n)^7 + 7*(M*n)^6 ≤ (m*N)^7 := by
    have ha : M*n+1 ≤ m*N := by omega
    have hb : 0 ≤ 21*(M*n)^5+35*(M*n)^4+35*(M*n)^3+21*(M*n)^2+7*(M*n)+1 := by
      positivity
    have hc := pow_le_pow_left₀ (show 0 ≤ M*n+1 by positivity) ha 7
    linarith only [hb,hc]
  have hb : 7*n^6 < M := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ M^6 by positivity)
    have hf := mul_pos hd (show 0 < n^7+1 by positivity)
    have hi : 0 < N^7 := by positivity
    linarith only [hf,hg,hi,he,s.equation]
  refine ⟨hr,hb,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ n^3 by positivity)
  have he1 := mul_lt_mul_of_pos_right hb hn
  have he2 := mul_lt_mul_of_pos_right p.upper hN
  linarith only [he1,he2,hr]

theorem second_small (p : Pair q n m) (s : Pair q N M) (h : n < N) :
    30618*(q-1)^12 < M^35 := by
  obtain ⟨hq,hq'⟩ := bounds p
  have hn : 0 < n := by have := p.base; omega
  have ht := (separated p s h).2.1
  have ha := pow_lt_pow_left₀ (show q-1 < n^14 by omega) (by omega)
    (by decide : (12:ℕ) ≠ 0)
  have hb := pow_lt_pow_left₀ ht (by positivity) (by decide : (35:ℕ) ≠ 0)
  have hc : n^168 ≤ n^210 := pow_le_pow_right₀ p.base.le (by decide)
  have hd : 0 < n^210 := by positivity
  linarith only [ha,hb,hc,hd]

def RightGap (q : ℤ) : Prop :=
  ∀ {n m : ℤ}, Pair q n m → ∀ t v : ℤ, 2 ≤ t → 0 < v → 2*v ≤ n^4 →
    v*m ≠ n*t → 0 < t^7-q*v^7 → t^35 < 30618*(t^7-q*v^7)^12

theorem at_most_two (gap : RightGap q) (p : Pair q n m)
    (s : Pair q N M) (u : Pair q K Z) (h : n < N) (k : N < K) : False := by
  have hN := s.base
  have ht := s.lower
  have hq := (bounds s).1
  have he : M^7-q*N^7 = q-1 := by linarith only [s.equation]
  have hv : 2*N ≤ K^4 := by
    have hk : 2 ≤ K := by omega
    have ha : K^2 ≤ K^4 := pow_le_pow_right₀ (by omega) (by decide)
    nlinarith only [hk,k,ha]
  have hc : N*Z ≠ K*M := by
    have ha := (separated s u k).1
    rw [mul_comm N Z, mul_comm K M]
    exact ne_of_lt ha
  have hu := gap u M N (by omega) (by omega) hv hc (by omega)
  rw [he] at hu
  exact (second_small p s h).not_ge hu.le


/-- An upper approximation to the seventh root, with a bound on its error. -/
def Upper (t d : ℤ) (r : ℕ) (A B : ℤ) : Prop :=
  0 < A ∧ 0 < B ∧ B ≤ (42*t^7)^r ∧
    0 < A^7-(t^7-d)*B^7 ∧
    (A^7-(t^7-d)*B^7)*(t^7)^r ≤ 2*d*(3*d^2)^r*B^6

def Neighbors (t d : ℤ) (r : ℕ) : Prop :=
  ∃ A B C D : ℤ, Upper t d r A B ∧ Upper t d (r+1) C D ∧ A*D ≠ C*B

structure Setup (t d e n m : ℤ) : Prop where
  ht : 2 ≤ t
  hd : 0 < d
  he : 0 < e
  hn : 0 < n
  hm : 0 < m
  small : 32*d ≤ t^7
  eqn : m^7 = (t^7-d)*n^7+e
  first : t^6 < n*d
  start : e*(42*t^7)^2*d^6 ≤ t^42
  step : (42*t^7)*(3*d^2)^6 ≤ (t^7)^6
  sep : 2*(3*d^2) ≤ t^7

variable {t d e : ℤ} {r : ℕ}

private lemma big_seven {a b y : ℤ} (ha : 0 < a) (hy : 0 < y)
    (hl : y^7 ≤ 2*a^7) (hab : a < b) : a^7+2*y^6 < b^7 := by
  have ha1 : a+1 ≤ b := by omega
  have hc := pow_le_pow_left₀ (show 0 ≤ a+1 by positivity) ha1 7
  have hd : 0 < 21*a^5+35*a^4+35*a^3+21*a^2+7*a+1 := by positivity
  have hh : y^6 ≤ 2*a^6 := by
    rcases le_total y a with h|h
    · have hx := pow_le_pow_left₀ hy.le h 6
      linarith only [hx,show 0 < a^6 by positivity]
    · apply le_of_mul_le_mul_right _ ha
      have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ y^6 by positivity)
      linarith only [hl,hx]
  linarith only [hd,hc,hh,show 0 < a^6 by positivity]

private lemma coincide (s : Setup t d e n m) {A B : ℤ} (h : Upper t d r A B)
    (hs : e*(42*t^7)^r ≤ n^6*t^6) (hf : n*d*(3*d^2)^r ≤ t^6*(t^7)^r) :
    m*B = n*A := by
  obtain ⟨hA,hB,hL,hE,hR⟩ := h
  have hn := s.hn
  have hm := s.hm
  have he := s.he
  have hd := s.hd
  have ht : 0 < t := by have := s.ht; omega
  have ha : n^7*(A^7-(t^7-d)*B^7) ≤ 2*(n*t*B)^6 := by
    apply le_of_mul_le_mul_right _ (show 0 < (t^7)^r by positivity)
    have hu := mul_le_mul_of_nonneg_left hR (show 0 ≤ n^7 by positivity)
    have hv := mul_le_mul_of_nonneg_right hf (show 0 ≤ n^6*B^6 by positivity)
    linarith only [hu,hv]
  have hb := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hL he.le).trans hs) (show 0 ≤ B^6 by positivity)
  have hc : (m*B)^7 = (t^7-d)*(n*B)^7 + e*B^7 := by
    linear_combination B^7*s.eqn
  have hp := mul_pos (show 0 < n^7 by positivity) hE
  have hq := mul_pos he (show 0 < B^7 by positivity)
  have hw := mul_le_mul_of_nonneg_right (show 2*d ≤ t^7 by have := s.small; omega)
    (show 0 ≤ (n*B)^7 by positivity)
  rcases lt_trichotomy (m*B) (n*A) with h|h|h
  · have hz : (n*t*B)^7 ≤ 2*(m*B)^7 := by linarith only [hc,hq,hw]
    have hh := big_seven (by positivity) (by positivity) hz h
    linarith only [hh,ha,hc,hq]
  · exact h
  · have hz : (n*t*B)^7 ≤ 2*(n*A)^7 := by linarith only [hp,hw]
    have hh := big_seven (by positivity) (by positivity) hz h
    linarith only [hh,hb,hc,hp,show 0 < (n*t*B)^6 by positivity]

private lemma next_bound (s : Setup t d e n m)
    (hl : t^6*(t^7)^r < n*d*(3*d^2)^r) :
    e*(42*t^7)^(r+2) ≤ n^6*t^6 := by
  have ht : 0 < t := by have := s.ht; omega
  have hd := s.hd
  have he := s.he
  have hn := s.hn
  have hh := mul_le_mul s.start
    (pow_le_pow_left₀ (by positivity) s.step r) (by positivity) (by positivity)
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl.le 6)
    (show 0 ≤ t^6 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < d^6*((3*d^2)^r)^6 by positivity)
  rw [mul_pow (42*t^7) ((3*d^2)^6), ← pow_mul, ← pow_mul, Nat.mul_comm 6 r,
    pow_mul, pow_mul] at hh
  rw [pow_add (42*t^7) r 2]
  linarith only [hh,hh']

theorem finite_upper (s : Setup t d e n m) (r : ℕ)
    (rows : ∀ i : ℕ, 1 ≤ i → i ≤ r → Neighbors t d i) :
    t^6*(t^7)^r < n*d*(3*d^2)^r := by
  induction r with
  | zero => simpa using s.first
  | succ r ih =>
    have ht : 0 < t := by have := s.ht; omega
    have hd := s.hd
    have he := s.he
    have hn := s.hn
    have hs := next_bound s (ih fun i hi hj => rows i hi (by omega))
    have hs' : e*(42*t^7)^(r+1) ≤ n^6*t^6 := by
      have ht1 : 1 ≤ t^7 := one_le_pow₀ (by omega)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega : r+1 ≤ r+2))
        he.le).trans hs
    obtain ⟨A,B,C,D,h1,h2,hne⟩ := rows (r+1) (by omega) le_rfl
    by_contra! hf
    have hf' : n*d*(3*d^2)^(r+1+1) ≤ t^6*(t^7)^(r+1+1) := by
      rw [pow_succ (3*d^2) (r+1), pow_succ (t^7) (r+1), ← mul_assoc (n*d), ← mul_assoc (t^6)]
      exact mul_le_mul hf (by have := s.sep; linarith [sq_nonneg d])
        (by positivity) (by positivity)
    have ha := coincide s h1 hs' hf
    have hb := coincide s h2 hs hf'
    apply hne
    apply mul_left_cancel₀ hn.ne'
    linear_combination B*hb - D*ha

theorem no_upper (s : Setup t d e n m)
    (rows : ∀ i : ℕ, 1 ≤ i → Neighbors t d i) : False := by
  have ht : 0 < t := by have := s.ht; omega
  have hd := s.hd
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (n*d) (by decide : (1:ℤ) < 2)
  have hl := finite_upper s r (fun i hi _ => rows i hi)
  have hu := pow_le_pow_left₀ (by positivity) s.sep r
  have hu' := hu.trans (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ t^6 from one_le_pow₀ (by omega)))
  have hw := mul_lt_mul_of_pos_right hr (show 0 < (3*d^2)^r by positivity)
  rw [mul_pow] at hu'
  exact (not_lt_of_ge hu') (hl.trans hw)

lemma setup_of_three (p : Pair q n m) (s : Pair q N M) (u : Pair q K Z)
    (h : n < N) (k : N < K) : Setup M (q-1) (N^7*(q-1)) K (N*Z) := by
  have hq := (bounds p).1
  have hd : 0 < q-1 := by omega
  have hN := s.base
  have hK : 0 < K := by omega
  have ht : 2 ≤ M := by have := s.lower; omega
  have ht0 : 0 < M := by omega
  have ht1 : 1 ≤ M := by omega
  have hN0 : 0 < N := by omega
  have hz : 0 < Z := hK.trans u.lower
  have hg := second_small p s h
  have he : M^7-(q-1) = q*N^7 := by linarith only [s.equation]
  have eq : (N*Z)^7 = (M^7-(q-1))*K^7+N^7*(q-1) := by
    rw [he]
    linear_combination N^7*u.equation
  have small : 2*(q-1) ≤ M^3 := by
    by_contra! hb
    have h1 := pow_le_pow_left₀ (show 0 ≤ M^3 by positivity) hb.le 12
    have h2 := pow_le_pow_right₀ ht1 (by decide : 35 ≤ 36)
    linarith only [h1,h2,hg,show 0 < (q-1)^12 by positivity]
  refine ⟨ht,hd,by positivity,hK,by positivity,?_,eq,?_,?_,?_,?_⟩
  · have h4 : (2:ℤ)^4 ≤ M^4 := pow_le_pow_left₀ (by decide) ht 4
    have hlt := mul_le_mul small h4 (by norm_num) (by positivity)
    linarith only [hlt]
  · have ha : N*Z+1 ≤ K*M := by
      have hx := (separated s u k).1
      rw [mul_comm N Z, mul_comm K M]
      omega
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (K*M)^6 by positivity)
    have hc := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ N*Z by positivity) (by omega : N*Z ≤ K*M) 6)
      (show 0 ≤ N*Z by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ K^6 by positivity)
    linarith only [hb,hc,eq,show 0 < N^7*(q-1) by positivity]
  · have h1 : 1764*(q-1)^6 ≤ M^21 := by
      by_contra! hb
      have hw := pow_le_pow_left₀ (show 0 ≤ M^21 by positivity) hb.le 2
      have hl := mul_le_mul hg.le (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) ht 7)
        (by norm_num) (by positivity)
      linarith only [hw,hl,show 0 < (q-1)^12 by positivity]
    have h2 : N^7*(q-1) ≤ M^7 := by
      linarith only [he,hd,show 0 < N^7 by positivity]
    have hw := mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ M^14 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hg.le (show 0 ≤ M^7 by positivity)]
  · have h2 := pow_le_pow_left₀ (by positivity) small 2
    have hlt := mul_le_mul h2 ht (by decide) (by positivity)
    linarith only [hlt, show 0 ≤ (q-1)^2 by positivity]

theorem exclude_three_of_neighbors (p : Pair q n m) (s : Pair q N M) (u : Pair q K Z)
    (h : n < N) (k : N < K) (rows : ∀ i : ℕ, 1 ≤ i → Neighbors M (q-1) i) : False :=
  no_upper (setup_of_three p s u h k) rows


private def a1 (w d : ℤ) : ℤ := 14*w + 440*d
private def b1 (w d : ℤ) : ℤ := 14*w + 442*d

set_option maxHeartbeats 4000000 in
private theorem upper1 {w : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (hw : 0 ≤ w)
    (he : t^7 = w+32*d) : Upper t d 1 (t*a1 w d) (b1 w d) := by
  have ht' : 0 < t := by omega
  refine ⟨by unfold a1; positivity,by unfold b1; positivity,?_,?_,?_⟩
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^1-b1 w d = 28*w + 902*d := by
      unfold b1; ring
    rw [eq]
    positivity
  · rw [mul_pow t (a1 w d), he]
    have eq : (w+32*d)*(a1 w d)^7-(w+32*d-d)*(b1 w d)^7 =
      8605184*w^5*d^3 + 1355316480*w^4*d^4 + 85385026048*w^3*d^5 + 2689633852416*w^2*d^6 +
      42361863866880*w*d^7 + 266880840170112*d^8 := by
      unfold a1 b1; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t (a1 w d), he]
    have eq : 2*d*(3*d^2)^1*(b1 w d)^6-
        ((w+32*d)*(a1 w d)^7-(w+32*d-d)*(b1 w d)^7)*(w+32*d)^1 =
      36572032*w^6*d^3 + 6927173120*w^5*d^4 + 546704154752*w^4*d^5 + 23011665714688*w^3*d^6 +
      544837364485248*w^2*d^7 + 6879946377238656*w*d^8 + 36198668264887680*d^9 := by
      unfold a1 b1; ring
    rw [eq]
    positivity

private def a2 (w d : ℤ) : ℤ := 294*w^2 + 18501*w*d + 291036*d^2
private def b2 (w d : ℤ) : ℤ := 294*w^2 + 18543*w*d + 292359*d^2

set_option maxHeartbeats 4000000 in
private theorem upper2 {w : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (hw : 0 ≤ w)
    (he : t^7 = w+32*d) : Upper t d 2 (t*a2 w d) (b2 w d) := by
  have ht' : 0 < t := by omega
  refine ⟨by unfold a2; positivity,by unfold b2; positivity,?_,?_,?_⟩
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^2-b2 w d = 1470*w^2 + 94353*w*d + 1513977*d^2 := by
      unfold b2; ring
    rw [eq]
    positivity
  · rw [mul_pow t (a2 w d), he]
    have eq : (w+32*d)*(a2 w d)^7-(w+32*d-d)*(b2 w d)^7 =
      1027974886952832*w^10*d^5 + 323812089390142080*w^9*d^6 + 45899936596937797920*w^8*d^7 +
      3855522925691481582720*w^7*d^8 + 212529768650524590599880*w^6*d^9 +
      8033326257769903493957736*w^5*d^10 + 210865003776630892102647870*w^4*d^11 +
      3795358171664448494603004780*w^3*d^12 + 44829748383524937240075262980*w^2*d^13 +
      313784880228020371007727501570*w*d^14 + 988339603204733633682396482583*d^15 := by
      unfold a2 b2; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t (a2 w d), he]
    have eq : 2*d*(3*d^2)^2*(b2 w d)^6-
        ((w+32*d)*(a2 w d)^7-(w+32*d-d)*(b2 w d)^7)*(w+32*d)^2 =
      10596048834744576*w^12*d^5 + 4009260209098652928*w^11*d^6 + 695284684613184456000*w^10*d^7 +
      73075840927283761338240*w^9*d^8 + 5184244040761875922272720*w^8*d^9 +
      261535833791249046985998000*w^7*d^10 + 9620562312014198229685780668*w^6*d^11 +
      259999682757714449254351593072*w^5*d^12 + 5123522779917322468742088558930*w^4*d^13 +
      71795739821807375935473712391550*w^3*d^14 + 679092818088235673619662859461295*w^2*d^15
      + 3892891882197682319299788142119564*w*d^16 + 10228069658968187542454044668292146*d^17 := by
      unfold a2 b2; ring
    rw [eq]
    positivity

private def a3 (w d : ℤ) : ℤ := 6860*w^3 + 647780*w^2*d + 20388620*w*d^2 + 213897160*d^3
private def b3 (w d : ℤ) : ℤ := 6860*w^3 + 648760*w^2*d + 20450360*w*d^2 + 214869500*d^3

set_option maxHeartbeats 4000000 in
private theorem upper3 {w : ℤ} (ht : 2 ≤ t) (hd : 0 < d) (hw : 0 ≤ w)
    (he : t^7 = w+32*d) : Upper t d 3 (t*a3 w d) (b3 w d) := by
  have ht' : 0 < t := by omega
  refine ⟨by unfold a3; positivity,by unfold b3; positivity,?_,?_,?_⟩
  · rw [← sub_nonneg, he]
    have eq : (42*(w+32*d))^3-b3 w d = 67228*w^3 + 6463688*w^2*d + 207147976*w*d^2 + 2212846084*d^3 := by
      unfold b3; ring
    rw [eq]
    positivity
  · rw [mul_pow t (a3 w d), he]
    have eq : (w+32*d)*(a3 w d)^7-(w+32*d-d)*(b3 w d)^7 =
      248283902508561920000000*w^15*d^7 + 117314143935295507200000000*w^14*d^8 +
      25867582524805777916160000000*w^13*d^9 + 3530874178506950057502720000000*w^12*d^10 +
      333660403903521383936083200000000*w^11*d^11 +
      23122000169643818474848776960000000*w^10*d^12 +
      1213861315428681238658429798400000000*w^9*d^13 +
      49159259837749064988288879886080000000*w^8*d^14 +
      1548438651602406008108092986036480000000*w^7*d^15 +
      37934562133942062290149038557218560000000*w^6*d^16 +
      716916771899842331412938181546301440000000*w^5*d^17 +
      10264205718477205373651278817695507200000000*w^4*d^18 +
      107765625535469015171116116010224705280000000*w^3*d^19 +
      783305527009251273914045106380279024640000000*w^2*d^20 +
      3524544988954799056807562589129685584640000000*w*d^21 +
      7400798504106650933713606899889532593920000000*d^22 := by
      unfold a3 b3; ring
    rw [eq]
    positivity
  · rw [← sub_nonneg, mul_pow t (a3 w d), he]
    have eq : 2*d*(3*d^2)^3*(b3 w d)^6-
        ((w+32*d)*(a3 w d)^7-(w+32*d-d)*(b3 w d)^7)*(w+32*d)^3 =
      5379513491869949824000000*w^18*d^7 + 3052223637205518069504000000*w^17*d^8 +
      817774386183367466644224000000*w^16*d^9 + 137476301465450590251311360000000*w^15*d^10
      + 16249952537529981073215256320000000*w^14*d^11 +
      1434169554001846560540482744064000000*w^13*d^12 +
      97944567296848895905888560764544000000*w^12*d^13 +
      5292351613638427437282091946790144000000*w^11*d^14 +
      229368566941320968945453502363928320000000*w^10*d^15 +
      8032880108720108977019584679834208000000000*w^9*d^16 +
      227872054709821057045494032663313076224000000*w^8*d^17 +
      5223517141682257781664546385956080826624000000*w^7*d^18 +
      96039933880429871825623054777165727275904000000*w^6*d^19 +
      1397105378776482636073437285866111341800960000000*w^5*d^20 +
      15726711771709610683108288102373918683900160000000*w^4*d^21 +
      132181547965861265351738396360284371484971520000000*w^3*d^22 +
      781148600699540605400869845731213633675566080000000*w^2*d^23 +
      2896500891407236682790078406030044423633994240000000*w*d^24 +
      5071745749445215320531190736191924389712429440000000*d^25 := by
      unfold a3 b3; ring
    rw [eq]
    positivity

theorem third_size (p : Pair q n m) (s : Pair q N M) (u : Pair q K Z)
    (h : n < N) (k : N < K) : M^20 < 9*K*(q-1)^5 := by
  have hs := setup_of_three p s u h k
  let d := q-1
  let t := M
  let w := t^7-32*d
  have hd : 0 < d := hs.hd
  have ht : 2 ≤ t := hs.ht
  have ht' : 0 < t := by omega
  have hw : 0 ≤ w := sub_nonneg.mpr hs.small
  have he : t^7 = w+32*d := by dsimp [w]; ring
  have hh : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → Neighbors t d i := by
    intro i hi hj
    interval_cases i
    · refine ⟨_,_,_,_,upper1 ht hd hw he,upper2 ht hd hw he,?_⟩
      apply ne_of_gt
      rw [← sub_pos]
      have eq : t*a1 w d*b2 w d-t*a2 w d*b1 w d = t*(48*d^3) := by
        unfold a1 a2 b1 b2; ring
      rw [eq]
      positivity
    · refine ⟨_,_,_,_,upper2 ht hd hw he,upper3 ht hd hw he,?_⟩
      apply ne_of_gt
      rw [← sub_pos]
      have eq : t*a2 w d*b3 w d-t*a3 w d*b2 w d = t*(1560*d^5) := by
        unfold a2 a3 b2 b3; ring
      rw [eq]
      positivity
  have hsize := finite_upper hs 2 hh
  linarith only [hsize]

end Geespe.Repeated

#print axioms Geespe.Repeated.separated
#print axioms Geespe.Repeated.second_small
#print axioms Geespe.Repeated.at_most_two
#print axioms Geespe.Repeated.exclude_three_of_neighbors
#print axioms Geespe.Repeated.third_size
