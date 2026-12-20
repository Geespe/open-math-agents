import OMAStatements.S_oeis_a066023

/-!
A necessary condition for an integral shifted ratio with at most three
labels among 0, 1, 2, 3.  The last equation is still an open Diophantine
case in this work.  All theorems here are unconditional.
-/

namespace A066023.Low

def Phi (x : ℤ) : ℤ := x^6-x^5+x^4-x^3+x^2-x+1

/-- Every divisor of the part of Phi away from seven is one modulo seven. -/
theorem divisor_residue {n : ℤ} {q : ℕ}
    (hq : (q:ℤ) ∣ Phi n) (h7 : ¬ 7 ∣ q) (b : ℕ) (hb : b ∣ q) :
    b % 7 = 1 := by
  have res : ∀ a : ℕ, a ∣ q → a ≡ 1 [MOD 7] := by
    intro a
    induction a using Nat.recOnMul with
    | zero => intro h; exact False.elim (h7 (dvd_trans (dvd_zero 7) h))
    | one => intro _; exact Nat.ModEq.refl _
    | prime p hp =>
      intro h
      have hp7 : p ≠ 7 := by rintro rfl; exact h7 h
      have hd : (p:ℤ) ∣ Phi n := dvd_trans (Int.ofNat_dvd.mpr h) hq
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      unfold Phi at hz
      push_cast at hz
      let : Fact p.Prime := ⟨hp⟩
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hu : (-(n : ZMod p))^7 = 1 := by
        linear_combination -((n : ZMod p)+1)*hz
      have he : -(n : ZMod p) ≠ 1 := by
        intro e
        have e' : (n : ZMod p) = -1 := by linear_combination -e
        rw [e'] at hz
        have hh : (7 : ZMod p) = 0 := by linear_combination hz
        have hpd := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using hh)
        exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hpd).elim hp.ne_one hp7
      have hnz : -(n : ZMod p) ≠ 0 := by
        intro e
        rw [e] at hu
        simp at hu
      have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
      rw [orderOf_eq_prime hu he] at ho
      exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr ho).symm
    | mul a b ha hb' =>
      intro h
      have ea := ha (dvd_trans (dvd_mul_right _ _) h)
      have eb := hb' (dvd_trans (dvd_mul_left _ _) h)
      simpa only [one_mul] using ea.mul eb
  exact res b hb

lemma seven_part {n f : ℕ} (hf : (f:ℤ) = Phi n) (h7 : 7 ∣ f) :
    7 ∣ n+1 ∧ ∃ q : ℕ, f = 7*q ∧ ¬ 7 ∣ q := by
  have hn : 7 ∣ n+1 := by
    have he : ((n : ℤ)+1)*f = (n : ℤ)^7+1 := by rw [hf]; unfold Phi; ring
    have h0 : (f : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr h7
    have e := congrArg (fun z : ℤ => (z : ZMod 7)) he
    push_cast at e
    rw [h0, mul_zero] at e
    have hpow : ∀ a : ZMod 7, a^7 = a := by decide
    rw [hpow] at e
    exact (ZMod.natCast_eq_zero_iff _ 7).mp (by push_cast; exact e.symm)
  obtain ⟨q, eq⟩ := h7
  refine ⟨hn, q, eq, ?_⟩
  obtain ⟨u, eu⟩ := hn
  have ex : (n:ℤ) = 7*u-1 := by omega
  rw [eq, ex] at hf
  push_cast at hf
  unfold Phi at hf
  have hq : (q:ℤ) = 1+7*(7^4*(u:ℤ)^6-7^4*u^5+3*7^3*u^4-5*7^2*u^3+5*7*u^2-3*u) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    linear_combination hf
  intro h
  obtain ⟨v, ev⟩ := h
  rw [ev] at hq
  push_cast at hq
  omega

/-- Split off the small factors of a triple, keeping their product exact. -/
lemma split_triple {q k x y z : ℕ} (hk : 0 < k) (hl : k < 7)
    (h : x*y*z = k*q) (res : ∀ b : ℕ, b ∣ q → b % 7 = 1) :
    0 < x%7 ∧ 0 < y%7 ∧ 0 < z%7 ∧ (x%7)*(y%7)*(z%7) = k := by
  have q0 : 0 < q := by
    by_contra! he
    have := res q (dvd_refl _)
    omega
  have x0 : 0 < x := by
    by_contra! he
    have := Nat.mul_pos hk q0
    rw [show x = 0 by omega, zero_mul, zero_mul] at h
    omega
  have y0 : 0 < y := by
    by_contra! he
    have := Nat.mul_pos hk q0
    rw [show y = 0 by omega, mul_zero, zero_mul] at h
    omega
  have hx : x ∣ k*q := ⟨y*z, by rw [← h, mul_assoc]⟩
  obtain ⟨a, u, ha, hu, ax⟩ := Nat.dvd_mul.mp hx
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hu
  have h1 : y*z = r*s := by
    apply Nat.eq_of_mul_eq_mul_left x0
    rw [← mul_assoc, h, hr, hs, ← ax]
    ring
  have hy : y ∣ r*s := ⟨z, h1.symm⟩
  obtain ⟨b, v, hb, hv, by'⟩ := Nat.dvd_mul.mp hy
  obtain ⟨c, hc⟩ := hb
  obtain ⟨w, hw⟩ := hv
  have cz : c*w = z := by
    apply Nat.eq_of_mul_eq_mul_left y0
    rw [h1, hc, hw, ← by']
    ring
  have abc : a*b*c = k := by rw [hr, hc]; ring
  have pa : 0 < a ∧ 0 < b ∧ 0 < c := by
    have p : 0 < a*b*c := by omega
    have ab := Nat.pos_of_mul_pos_right p
    exact ⟨Nat.pos_of_mul_pos_right ab, Nat.pos_of_mul_pos_left ab, Nat.pos_of_mul_pos_left p⟩
  have la := Nat.le_of_dvd hk (show a ∣ k from ⟨r, hr⟩)
  have lb := Nat.le_of_dvd hk (show b ∣ k from ⟨a*c, by rw [← abc]; ring⟩)
  have lc := Nat.le_of_dvd hk (show c ∣ k from ⟨a*b, by rw [← abc]; ring⟩)
  have ru := res u ⟨s,hs⟩
  have rv := res v ⟨u*w, by rw [hs,hw]; ring⟩
  have rw' := res w ⟨u*v, by rw [hs,hw]; ring⟩
  have ex : x%7 = a := by
    rw [← ax, Nat.mul_mod, ru, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have ey : y%7 = b := by
    rw [← by', Nat.mul_mod, rv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have ez : z%7 = c := by
    rw [← cz, Nat.mul_mod, rw', mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ex, ey, ez]
  exact ⟨pa.1,pa.2.1,pa.2.2,abc⟩

lemma small_product {n f x y z : ℕ} (hf : (f:ℤ) = Phi n)
    (pos : 0 < x*y*z) (lt : x*y*z < f) (hd : f ∣ 7*(x*y*z)) :
    7 ∣ n+1 ∧ 0 < x%7 ∧ 0 < y%7 ∧ 0 < z%7 ∧
    (x%7)*(y%7)*(z%7) < 7 ∧ 7*(x*y*z) = (x%7)*(y%7)*(z%7)*f := by
  have h7 : 7 ∣ f := by
    by_contra h
    have hc := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h).symm
    exact lt.not_ge (Nat.le_of_dvd pos (hc.dvd_of_dvd_mul_left hd))
  obtain ⟨hn, q, eq, hq⟩ := seven_part hf h7
  have hdiv : q ∣ x*y*z := by
    rw [eq] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) hd
  obtain ⟨k,hk⟩ := hdiv
  have he : x*y*z = k*q := by rw [hk, mul_comm]
  have pk : 0 < k := Nat.pos_of_mul_pos_right (he ▸ pos : 0 < k*q)
  have lk : k < 7 := by
    rw [he,eq] at lt
    exact Nat.lt_of_mul_lt_mul_right lt
  have hres := divisor_residue (n := (n:ℤ)) (q := q)
    (by rw [← hf]; exact Int.ofNat_dvd.mpr ⟨7, by rw [eq, mul_comm]⟩) hq
  obtain ⟨px,py,pz,ek⟩ := split_triple pk lk he hres
  refine ⟨hn,px,py,pz,by omega,?_⟩
  rw [ek, he, eq]
  ring


lemma size {n f x w : ℕ} (hn : 1 < n) (hf : (f:ℤ) = Phi n)
    (he : x+w+n = n^2+1) : (x+w)^2*n^2 < f := by
  zify at hn he ⊢
  have h : (x:ℤ)+w = (n:ℤ)^2-n+1 := by linarith
  rw [h, hf]
  unfold Phi
  have hp : 0 ≤ (n:ℤ)-2 := by omega
  have : 0 < ((n:ℤ)-2)^5+8*((n:ℤ)-2)^4+25*((n:ℤ)-2)^3+
      38*((n:ℤ)-2)^2+27*((n:ℤ)-2)+7 := by positivity
  linarith only [this]

lemma with_three {n f x y w : ℕ} (hf : (f:ℤ) = Phi n)
    (hpos : 0 < x*y*w) (hsmall : 4*(x*y*w) < f)
    (diff : 7 ∣ n+1 → x%7 ≠ y%7) : ¬ f ∣ 7*(x*y*w) := by
  intro hd
  obtain ⟨h7,hx,hy,hw,_,e⟩ := small_product hf hpos (by omega) hd
  have hxy : 2 ≤ (x%7)*(y%7) := by
    have := diff h7
    rcases lt_or_gt_of_ne this with h | h
    · exact le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul hx (by omega))
    · exact le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul (by omega) hy)
  have hh := Nat.mul_le_mul hxy hw
  have h2 := Nat.mul_le_mul_right f hh
  omega

/-- The four positive magnitudes of the slope differences are
x = T, y = T-1, z = T+n-1, w = n^2-n+1-T.  The divisibility hypotheses
allow the exceptional factor 7 in the cyclotomic value. -/
theorem low_triple {n f x y z w : ℕ} (hn : 1 < n) (hf : (f:ℤ) = Phi n)
    (hy : 0 < y) (hw : 0 < w) (hx : x = y+1) (hz : z = y+n)
    (he : x+w+n = n^2+1)
    (hd : f ∣ 7*(x*y*z) ∨ f ∣ 7*(x*y*w) ∨ f ∣ 7*(x*z*w) ∨ f ∣ 7*(y*z*w)) :
    7 ∣ n+1 ∧ x%7 = 3 ∧ y%7 = 2 ∧ z%7 = 1 ∧ 7*(x*y*z) = 6*f ∧
    ¬ f ∣ 7*(x*y*w) ∧ ¬ f ∣ 7*(x*z*w) ∧ ¬ f ∣ 7*(y*z*w) := by
  have hbound := size hn hf he
  have xl : 0 < x := by omega
  have zl : 0 < z := by omega
  have zz : z ≤ n^2 := by omega
  have xx : x ≤ z := by omega
  have yx : y ≤ x := by omega
  have ss : 4*(x*z*w) < f := by
    have h : 4*(x*w) ≤ (x+w)^2 := by
      zify
      nlinarith [sq_nonneg ((x:ℤ)-w)]
    calc
      4*(x*z*w) = 4*(x*w)*z := by ring
      _ ≤ (x+w)^2*n^2 := Nat.mul_le_mul h zz
      _ < f := hbound
  have s1 : 4*(x*y*w) < f := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (yx.trans xx)))) ss
  have s2 : 4*(y*z*w) < f := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ yx))) ss
  have e1 := with_three hf (by positivity) s1 (by intro _; omega)
  have e2 := with_three hf (by positivity) ss (by intro h; omega)
  have e3 := with_three hf (by positivity) s2 (by intro h; omega)
  have h0 := hd.resolve_right (fun h => h.elim e1 (fun h' => h'.elim e2 e3))
  have sm : x*y*z < f := by
    rw [pow_two] at hbound
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) zz) hbound
  obtain ⟨h7,ax,ay,az,lt,ek⟩ := small_product hf (by positivity) sm h0
  have order : x%7 = y%7+1 ∧ y%7 = z%7+1 := by omega
  have eq : z%7 = 1 := by
    by_contra! h
    have b := Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ x%7 by omega)
      (show 3 ≤ y%7 by omega)) (show 2 ≤ z%7 by omega)
    omega
  have ex : x%7 = 3 := by omega
  have ey : y%7 = 2 := by omega
  rw [ex,ey,eq] at ek
  exact ⟨h7,ex,ey,eq,ek,e1,e2,e3⟩


/-- Expand the polynomial after taking out the first three labelled factors. -/
def remainder (n m : ℤ) : ℤ :=
  m^4 + m^3*(-n^2+n-1) + m^2*(n^4-n^3+2*n^2-n+1) +
  m*(-n^6+n^5-2*n^4+2*n^3-2*n^2+n-1) +
  n^8-n^7+2*n^6-2*n^5+3*n^4-2*n^3+2*n^2-n+1

lemma three_factor_identity (n m : ℤ) :
    Phi m = Phi n * (1-(m-n)*(n^4+n^2+1)) + (m-n)*(m+n^2)*remainder n m := by
  unfold Phi remainder
  ring

lemma residual_dvd {n t m : ℤ} (h7 : 7 ∣ n+1)
    (hm : m+1 = (n+1)*t)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n) :
    n^7+1 ∣ m^7+1 := by
  obtain ⟨u, hu⟩ := h7
  have h : t * (m-n)*(m+n^2) = 6*Phi n*u*(n+1) := by
    calc
      t * (m-n)*(m+n^2) = (t*(t-1)*(t+n-1))*(n+1)^2 := by
        rw [show m = (n+1)*t-1 by linarith]
        ring
      _ = 7*(t*(t-1)*(t+n-1))*u*(n+1) := by
        linear_combination t*(t-1)*(t+n-1)*(n+1)*hu
      _ = _ := by rw [he]
  have e : ∀ x : ℤ, x^7+1 = (x+1)*Phi x := by intro x; unfold Phi; ring
  refine ⟨t*(1-(m-n)*(n^4+n^2+1))+6*u*(n+1)*remainder n m, ?_⟩
  rw [e m, e n, hm, three_factor_identity n m]
  linear_combination (n+1)*remainder n m*h

/-- Every positive solution in the allowed interval produces a strict
counterexample to the proposed formula for the original infimum. -/
theorem residual_counterexample {n t f : ℕ} (hn : 1 < n) (ht : 1 < t)
    (hu : t+n ≤ n^2) (hf : (f:ℤ) = Phi n)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*f) :
    let m := (n+1)*t-1
    n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1 ∧ OMA.S_oeis_a066023.a n < n^3 := by
  let m := (n+1)*t-1
  have hp : 0 < (n+1)*t := by positivity
  have hm : m+1 = (n+1)*t := by unfold m; omega
  have hl : n < m := by
    have hh := Nat.mul_lt_mul_of_pos_left ht (show 0 < n+1 by omega)
    omega
  have hh : m < n^3 := by
    have h1 := Nat.mul_le_mul_left (n+1) hu
    nlinarith only [h1,hm]
  have h7 : 7 ∣ n+1 := (seven_part hf (by omega)).1
  have hd : n^7+1 ∣ m^7+1 := by
    have hm' : (m:ℤ)+1 = (n+1:ℤ)*t := by exact_mod_cast hm
    have h7' : (7:ℤ) ∣ (n:ℤ)+1 := by exact_mod_cast h7
    have he' : 7*((t:ℤ)*(t-1:ℤ)*(t+n-1:ℤ)) = 6*Phi n := by
      rw [← hf]
      zify [ht.le, show 1 ≤ t+n by omega] at he
      exact he
    exact_mod_cast residual_dvd h7' hm' he'
  refine ⟨hl,hh,hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have hk1 : 1 < k := by
    by_contra! le
    have b := Nat.mul_le_mul_left (n^7+1) le
    have l : n^7 < m^7 := Nat.pow_lt_pow_left hl (by decide)
    omega
  have hmS : m ∈ {v : ℕ | ∃ k : ℕ, 1 < k ∧ v^7+1 = k*(n^7+1)} :=
    ⟨k,hk1,hk.trans (mul_comm _ _)⟩
  exact lt_of_le_of_lt (Nat.sInf_le hmS) hh


/-- A divisor of n+1 on which the linear solution T=3 occurs
also yields a congruence modulo its square. -/
theorem lift_linear {n t a : ℤ} (h7 : 7 ∣ n+1)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n)
    (ha : a ∣ n+1) (ht : a ∣ t-3) :
    a^2 ∣ 11*(t-3)+24*(n+1) := by
  obtain ⟨w,hw⟩ := h7
  obtain ⟨v,hv⟩ := ha
  obtain ⟨r,hr⟩ := ht
  let P := 6*(n+1)^3*w-6*(n+1)^3+18*(n+1)^2-30*(n+1)+30
  have H : 11*(t-3)+24*(n+1) =
      (n+1)^2*P-5*(t-3)*(n+1)-(t-3)^2*(n+t+4) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    unfold P
    unfold Phi at he
    linear_combination he + 6*(n+1)^5*hw
  refine ⟨v^2*P-5*r*v-r^2*(n+t+4), ?_⟩
  rw [H, hv, hr]
  ring

lemma estimate {n t : ℤ} (hn : 10 ≤ n) (ht : 1 < t)
    (hu : t+n ≤ n^2) (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n) :
    10*(n+1)^2 < 11*(t-3)+24*(n+1) ∧ 11*(t-3)+24*(n+1) < 11*(n+1)^2 := by
  refine ⟨?_, by linarith⟩
  let U := 10*n^2-4*n+19
  have gap : 7*U*(U-11)*(U+11*(n-1)) < 6*11^3*Phi n := by
    have h0 : 0 ≤ n-10 := by omega
    have h : 0 < 986*(n-10)^6+51874*(n-10)^5+1100986*(n-10)^4+
        11875480*(n-10)^3+66499422*(n-10)^2+169179054*(n-10)+108867814 := by
      positivity
    unfold U Phi
    linarith only [h]
  by_contra! h
  have le : 11*t ≤ U := by unfold U; linarith
  have h1 : 7*(11*t)*(11*(t-1))*(11*(t+n-1)) ≤ 7*U*(U-11)*(U+11*(n-1)) := by
    have pU : 0 < U := by linarith
    have pV : 0 < U-11 := by linarith
    have pW : 0 < t+n-1 := by linarith
    gcongr <;> linarith
  linarith only [gap,h1,he]

/-- The entire modulus cannot be on the linear branch. -/
theorem exclude_linear {n t : ℤ} (hn : 1 < n) (ht : 1 < t) (hu : t+n ≤ n^2)
    (h7 : 7 ∣ n+1) (he : 7*(t*(t-1)*(t+n-1)) = 6*Phi n) :
    ¬ n+1 ∣ t-3 := by
  intro hd
  by_cases hl : 10 ≤ n
  · obtain ⟨r,hr⟩ := lift_linear h7 he (dvd_refl _) hd
    obtain ⟨h1,h2⟩ := estimate hl ht hu he
    rw [hr] at h1 h2
    have hp : 0 < (n+1)^2 := by positivity
    have l : 10 < r := lt_of_mul_lt_mul_left (by linarith only [h1] :
      (n+1)^2*10 < (n+1)^2*r) hp.le
    have u : r < 11 := lt_of_mul_lt_mul_left (by linarith only [h2] :
      (n+1)^2*r < (n+1)^2*11) hp.le
    omega
  · have e : n = 6 := by omega
    subst n
    have s : t = 3 ∨ t = 10 ∨ t = 17 ∨ t = 24 := by omega
    rcases s with e | e | e | e <;> subst t <;> norm_num [Phi] at he

end A066023.Low

#print axioms A066023.Low.low_triple
#print axioms A066023.Low.residual_counterexample
#print axioms A066023.Low.exclude_linear

