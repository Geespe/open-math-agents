import OMAReductions.R_oeis_a066023_R4

/-!
# A large-prime-power criterion for A066023

Adapted from the Apache-2.0-licensed submissions to lefttosolve2/open-math-agents
by RoaringRagnar (R1, PR 90015) and wesleyfei1 (R3 and R4, PRs 173233 and
173482). Uses the statement by gblacher2. Their minimum, torsion and root
arguments are combined here with the second descent for arbitrary shifted
ratios and a new bound on the size of the cyclotomic prime power.
-/
namespace A066023Family
open OMA.S_oeis_a066023 Polynomial
open scoped Polynomial

-- Minimum and torsion lemmas from R1.
private lemma split7 {R : Type*} [CommRing R] (x : R) :
    (x+1)*(x^6 - x^5 + x^4 - x^3 + x^2 - x + 1) = x^7+1 := by ring

private lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

private lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

private lemma torsion {n m g : ℕ} (hg : g ∣ n+1)
    (hv : n^7+1 ∣ m^7+1) (ha : ¬ g ∣ m+1) : 7 ∣ g.totient := by
  let : NeZero g := ⟨by intro h; rw [h] at hg; simp at hg⟩
  let x : ZMod g := -(m : ZMod g)
  have hn : n+1 ∣ n^7+1 := by
    exact_mod_cast (show (n:ℤ)+1 ∣ (n:ℤ)^7+1 by rw [← split7]; exact dvd_mul_right _ _)
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hg.trans (hn.trans hv))
  push_cast at h0
  have hpow : x^7 = 1 := by dsimp [x]; linear_combination -h0
  let u : (ZMod g)ˣ := ⟨x, x^6, by convert hpow using 1; ring,
                                 by convert hpow using 1; ring⟩
  have h7 : u^7 = 1 := Units.ext (by simpa [u] using hpow)
  have hne : u ≠ 1 := by
    intro h
    apply ha
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have e := congrArg Units.val h
    change -(m : ZMod g) = 1 at e
    push_cast
    linear_combination -e
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← ZMod.card_units_eq_totient, ← orderOf_eq_prime h7 hne]
  exact orderOf_dvd_card

private lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv


-- Root classification and projective bound from R3.
private theorem cast_cyclotomicValue {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (n : ZMod q)^6 - (n : ZMod q)^5 + (n : ZMod q)^4 - (n : ZMod q)^3 +
      (n : ZMod q)^2 - n + 1 = 0 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  simpa [cyclotomicValue] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

private theorem dvd_pow_seven_add_one {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (q : ℤ) ∣ (n : ℤ)^7 + 1 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hid : (n : ℤ)^7 + 1 = ((n : ℤ) + 1) * cyclotomicValue n := by
    unfold cyclotomicValue
    ring
  rw [hid]
  exact Dvd.dvd.mul_left h _

private theorem neg_natCast_seventh_eq_one {q n : ℕ} (h : (q : ℤ) ∣ (n : ℤ)^7 + 1) :
    (-(n : ZMod q))^7 = 1 := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hzero
  linear_combination -hzero

private theorem lift_seventh_root {p e : ℕ} (hp : p.Prime) (hp7 : p ≠ 7) {x y : ℤ}
    (hx : (x : ZMod (p^e))^7 = 1) (hy : (y : ZMod (p^e))^7 = 1)
    (hx' : (x : ZMod p)^7 = 1) (hxy : (x : ZMod p) = (y : ZMod p)) :
    (x : ZMod (p^e)) = (y : ZMod (p^e)) := by
  let geometricSeven := fun x y : ℤ => x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  let : Fact p.Prime := ⟨hp⟩
  have hseven : (7 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using h)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hx'
  have hgeom : ¬ (p : ℤ) ∣ geometricSeven x y := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    have hmul : (7 : ZMod p) * (x : ZMod p)^6 = 0 := by
      unfold geometricSeven at hz
      push_cast at hz
      rw [← hxy] at hz
      linear_combination hz
    exact (mul_ne_zero hseven (pow_ne_zero _ hx0)) hmul
  have hpow : (p : ℤ)^e ∣ (x - y) * geometricSeven x y := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hid : (x - y) * geometricSeven x y = x^7-y^7 := by
      unfold geometricSeven
      ring
    rw [hid]
    push_cast
    rw [hx, hy, sub_self]
  have hd := (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right e hgeom hpow
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  exact sub_eq_zero.1 (by simpa using hd)

private theorem root_index_of_prime_power {n m p e : ℕ}
    (hp : p.Prime) (hp7 : p ≠ 7) (he : 0 < e)
    (hcyclo : ((p^e : ℕ) : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1))
    (hdiv : n^7 + 1 ∣ m^7 + 1) :
    ∃ i < 7, (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  let : Fact p.Prime := ⟨hp⟩
  have hprime_dvd : (p : ℤ) ∣ ((p^e : ℕ) : ℤ) := by
    exact_mod_cast (show p ∣ p^e from dvd_pow_self _ he.ne')
  have hcyclo' := hprime_dvd.trans hcyclo
  have hnQ := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo)
  have hmQ := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo).trans (by exact_mod_cast hdiv))
  have hnP := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo')
  have hmP := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo').trans (by exact_mod_cast hdiv))
  have hn_not_one : (-(n : ZMod p)) ≠ 1 := by
    intro h
    have hn_eq : (n : ZMod p) = -1 := by linear_combination -h
    have hz := cast_cyclotomicValue hcyclo'
    rw [hn_eq] at hz
    norm_num at hz
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using hz)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hord : orderOf (-(n : ZMod p)) = 7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).1
      (orderOf_dvd_of_pow_eq_one hnP)).resolve_left
      (fun h => hn_not_one (orderOf_eq_one_iff.1 h))
  have hprim : IsPrimitiveRoot (-(n : ZMod p)) 7 := by
    rw [← hord]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨i, hi, hei⟩ := hprim.eq_pow_of_pow_eq_one hmP
  have hiQ : (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
    have hQ : ((-(n : ZMod (p^e)))^i)^7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hnQ, one_pow]
    have hP : ((-(n : ZMod p))^i)^7 = 1 := by rw [hei, hmP]
    simpa using lift_seventh_root hp hp7 (x := (-(n : ℤ))^i) (y := -(m : ℤ))
      (by push_cast; exact hQ) (by push_cast; exact hmQ)
      (by push_cast; exact hP) (by push_cast; exact hei)
  exact ⟨i, hi, hiQ⟩

private theorem projective_large_label {n m g u v p e : ℕ}
    (hn : 1 < n) (hl : n < m) (ht : m < n^3)
    (hnu : n+1 = g*u) (hmv : m+1 = g*v)
    (hd : n^7+1 ∣ m^7+1) (hp : p.Prime) (hF : (p:ℤ)^e ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1))
    (hlarge : (u:ℤ)*(n:ℤ)^3 < (p:ℤ)^e) :
    (p:ℤ)^e ∣ (n:ℤ)^2*v-u*((n:ℤ)-1) := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℤ) := by omega
  have huN : u ≠ 0 := by rintro rfl; simp at hnu
  have hgN : g ≠ 0 := by rintro rfl; simp at hnu
  have hu0 : 0 < (u:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero huN
  have hg0 : 0 < (g:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hgN
  have hU : (g:ℤ)*u = (n:ℤ)+1 := by exact_mod_cast hnu.symm
  have hV : (g:ℤ)*v = (m:ℤ)+1 := by exact_mod_cast hmv.symm
  have hmlo : (n:ℤ) < m := by exact_mod_cast hl
  have hmhi : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast ht
  have hgt : (u:ℤ) < v := by
    apply lt_of_mul_lt_mul_left (a:=(g:ℤ)) _ hg0.le
    rw [hU,hV]; omega
  have hvh : (v:ℤ) < u*((n:ℤ)^2-n+1) := by
    apply lt_of_mul_lt_mul_left (a:=(g:ℤ)) _ hg0.le
    rw [← mul_assoc,hU,hV]
    nlinarith only [hmhi]
  have h8 : (8:ℤ) ≤ (u:ℤ)*(n:ℤ)^3 := by
    exact (by decide : (8:ℤ) ≤ 1*2^3).trans
      (mul_le_mul (by omega) (pow_le_pow_left₀ (by norm_num) hnz 3) (by norm_num) hu0.le)
  have he : 0 < e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at hlarge
    omega
  have h7 : p ≠ 7 := by
    rintro rfl
    have h2 : 2 ≤ e := by
      by_contra! h
      rw [show e=1 by omega,pow_one] at hlarge
      omega
    have h49 : (49:ℤ) ∣ cyclotomicValue n := (pow_dvd_pow (7:ℤ) h2).trans hF
    have hnon : ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 := by decide +kernel
    exact hnon (n:ZMod 49) (by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).2 h49
      simpa [cyclotomicValue] using h)
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : (p:ℤ) ∣ cyclotomicValue n :=
    (dvd_pow_self (p:ℤ) he.ne').trans hF
  have hpg : ¬ (p:ℤ) ∣ g := by
    intro h
    have hlin : (p:ℤ) ∣ (n:ℤ)+1 := hU ▸ (dvd_mul_of_dvd_left h (u:ℤ))
    have hfac : cyclotomicValue n - 7 =
        ((n:ℤ)+1)*((n:ℤ)^5-2*n^4+3*n^3-4*n^2+5*n-6) := by unfold cyclotomicValue; ring
    have hdif : (p:ℤ) ∣ cyclotomicValue n-7 := hfac ▸ dvd_mul_of_dvd_left hlin _
    have hh : (p:ℤ) ∣ 7 := by simpa using dvd_sub hpm hdif
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hh : p ∣ 7))
  have hcop : IsCoprime ((p:ℤ)^e) (g:ℤ) := (hprime.coprime_iff_not_dvd.mpr hpg).pow_left
  have hQ : ((p^e : ℕ):ℤ) ∣ cyclotomicValue n := by simpa only [Nat.cast_pow, cyclotomicValue] using hF
  obtain ⟨i,hi,hlabel⟩ := root_index_of_prime_power hp h7 he hQ hd
  have hzero : ((n:ZMod (p^e))^7+1) = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^e)).mpr (dvd_pow_seven_add_one hQ)
    simpa using hz
  have castD (w : ℤ) (hz : (w : ZMod (p^e)) = 0) : (p:ℤ)^e ∣ w := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have cancel (w z : ℤ) (heq : (g:ℤ)*w = z) (hz : (z:ZMod (p^e))=0) : (p:ℤ)^e ∣ w :=
    hcop.dvd_of_dvd_mul_left (heq ▸ castD z hz)
  have exclude (w : ℤ) (hw : (p:ℤ)^e ∣ w) (h0 : 0<w) (hle : w≤u*(n:ℤ)^3) : False :=
    (not_lt_of_ge ((Int.le_of_dvd h0 hw).trans hle)) hlarge
  have n2 : (n:ℤ) ≤ (n:ℤ)^2 := by
    nlinarith only [mul_nonneg hn0.le (show 0≤(n:ℤ)-1 by omega)]
  have n3 : (n:ℤ)^2 ≤ (n:ℤ)^3 := by nlinarith only [mul_le_mul_of_nonneg_left n2 hn0.le]
  have p2 := mul_le_mul_of_nonneg_left n2 hu0.le
  have p3 := mul_le_mul_of_nonneg_left n3 hu0.le
  have p1 := mul_le_mul_of_nonneg_left (show (1:ℤ)≤n by omega) hu0.le
  interval_cases i
  · have hh := cancel v ((m:ℤ)+1) hV (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [hvh,p3,p1])).elim
  · have hh := cancel ((v:ℤ)-u) ((m:ℤ)-n) (by linear_combination hV-hU)
      (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [hvh,p3,p1,hu0])).elim
  · have hh := cancel ((v:ℤ)+u*((n:ℤ)-1)) ((m:ℤ)+(n:ℤ)^2)
      (by linear_combination hV+((n:ℤ)-1)*hU) (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by nlinarith only [hgt,p1,hu0]) (by nlinarith only [hvh,p3])).elim
  · have hh := cancel ((u:ℤ)*((n:ℤ)^2-n+1)-v) ((n:ℤ)^3-m)
      (by linear_combination ((n:ℤ)^2-n+1)*hU-hV) (by push_cast; linear_combination -hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [p3,p1,hgt,hu0])).elim
  · have hh := cancel ((v:ℤ)+u*((n:ℤ)^3-n^2+n-1)) ((m:ℤ)+(n:ℤ)^4)
      (by linear_combination hV+((n:ℤ)^3-n^2+n-1)*hU) (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by nlinarith only [p3,p1,hgt,hu0]) (by nlinarith only [hvh])).elim
  · exact cancel _ ((n:ℤ)^2*m+1) (by linear_combination (n:ℤ)^2*hV-((n:ℤ)-1)*hU)
      (by push_cast; linear_combination (n:ZMod (p^e))^2*hlabel+hzero)
  · have hh := cancel ((n:ℤ)*v-u) ((n:ℤ)*m-1)
      (by linear_combination (n:ℤ)*hV-hU) (by push_cast; linear_combination (n:ZMod (p^e))*hlabel-hzero)
    exact (exclude _ hh (by nlinarith only [mul_lt_mul_of_pos_left hgt hn0,p1])
      (by nlinarith only [mul_lt_mul_of_pos_left hvh hn0,p2,hu0])).elim


-- Second descent.
private lemma order_parameters {n a b k : ℤ}
    (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hab : IsCoprime a b)
    (han : a < n) (hna : n < a^2) (hk : k*(a*n^2+b)+a=b*n^5)
    (hi : k < n^3) : b < a := by
  have hn0 : 0 < n := by omega
  have hs : 0 < a*n^2+b := by positivity
  have hbnd := mul_lt_mul_of_pos_right hi hs
  have hba : b ≤ a := by
    by_contra! hh
    have hn2 : n+1 ≤ n^2 := by nlinarith only [hn]
    have h35 : n^3 ≤ n^5 := pow_le_pow_right₀ (by omega) (by decide)
    have h1 := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega)
      (sub_nonneg.mpr h35)
    have h2 := mul_le_mul_of_nonneg_right (show a+1 ≤ n by omega)
      (pow_nonneg hn0.le 3)
    have h3 := mul_le_mul_of_nonneg_right hn2 (pow_nonneg hn0.le 3)
    have h13 : n ≤ n^3 := by
      simpa using (pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 1 ≤ 3))
    nlinarith only [hbnd,hk,h1,h2,h3,h13,han]
  rcases hba.eq_or_lt with he|he
  · subst b
    obtain ⟨x,y,hxy⟩ := hab
    have hle : a ≤ 1 := Int.le_of_dvd (by decide : (0:ℤ)<1)
      ⟨x+y,by linear_combination -hxy⟩
    have : a=1 := by omega
    rw [this] at hna
    omega
  · exact he

private lemma carry {n a b : ℤ} (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (han : a<n) (hl : n*a<b^3) (hv : a*n^2+b ∣ n^7+1) :
    ∃ c : ℤ, 0<c ∧ c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨c,hc⟩ := OMA.R_oeis_a066023_R4.complementary_linear hv
  have h1 := mul_lt_mul_of_pos_left hl hn
  have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ han ha.le (by decide : 2≠0)) ha
  have hpos : 0 < (a*n^2+b)*c := by nlinarith only [hc,h1,h2]
  refine ⟨c,(mul_pos_iff_of_pos_left (by positivity)).mp hpos,?_⟩
  linear_combination -hc

private lemma transfer {n a b c u B : ℤ}
    (hn : 0<n) (ha : 0<a) (hb : 0<b) (hba : b<a)
    (hu : 0<u) (hB : 0<B) (hab : IsCoprime a b) (huB : IsCoprime u B)
    (hS : c*(a*n^2+b)=n*b^3-a^3)
    (hr : (n+1)*B=u*(a^2-a*b+b^2+c)) :
    let C := a^2-a*b+b^2
    let H := B-u*c
    let E := B*b^3-a*(B-H)*C
    0 < H ∧ n*B < u*a^2 ∧ u ∣ a+b ∧ a ∣ B-u*b^2 ∧ IsCoprime E a ∧
    u*E = a*H^2+b*B^2 ∧
    (a*n^2+b)*E = u*(a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6) := by
  let C := a^2-a*b+b^2
  let H := B-u*c
  let E := B*b^3-a*(B-H)*C
  have hC : 0<C := by
    unfold C
    nlinarith only [mul_pos ha (sub_pos.mpr hba), sq_nonneg b]
  have hCl : C < a^2 := by unfold C; nlinarith only [mul_pos hb (sub_pos.mpr hba)]
  have hnb : n*B = u*C-H := by unfold C H; linear_combination hr
  have hrel : (a+b)*B=u*(b^3-a*c*(n-1)) := by
    apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
    linear_combination (a+b)*hr + u*hS
  have hue : u*E=a*H^2+b*B^2 := by
    dsimp only [E,H,C]
    linear_combination -B*hrel + a*u*c*hr
  have hE : 0<E := (mul_pos_iff_of_pos_left hu).mp (by rw [hue]; positivity)
  have hH : 0<H := by
    have hz : b^3 < a*C := by
      unfold C
      nlinarith only [mul_pos (sub_pos.mpr hba) (show 0<a^2+b^2 by positivity)]
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show B ≤ B-H by omega)
      (mul_nonneg ha.le hC.le)
    unfold E at hE
    nlinarith only [hE,hh,mul_lt_mul_of_pos_left hz hB]
  have hnB : n*B < u*a^2 := by
    linarith only [hnb,hH,mul_lt_mul_of_pos_left hCl hu]
  have hus : u ∣ a+b := huB.dvd_of_dvd_mul_right ⟨_,hrel⟩
  have hau : IsCoprime a u := by
    have hp : IsCoprime a (a+b) := by simpa [add_comm] using hab.add_mul_left_right 1
    exact hp.of_isCoprime_of_dvd_right hus
  have had : a ∣ B-u*b^2 := hab.dvd_of_dvd_mul_left
    ⟨-B-u*c*(n-1),by linear_combination hrel⟩
  have haB : IsCoprime a B := by
    obtain ⟨t,ht⟩ := had
    rw [show B=u*b^2+a*t by linarith only [ht]]
    exact (hau.mul_right (hab.pow_right (n:=2))).add_mul_left_right t
  have haE : IsCoprime E a := by
    rw [show E=B*b^3+a*(-(B-H)*C) by unfold E; ring]
    exact ((haB.mul_right (hab.pow_right (n:=3))).add_mul_left_right _).symm
  refine ⟨hH,hnB,hus,had,haE,hue,?_⟩
  apply mul_left_cancel₀ (show n+1≠0 by omega)
  linear_combination (a*n^2+b)*b^3*hr + u*(b^3-a*(n+1)*(a^2-a*b+b^2))*hS

lemma Fdvd {a b u H B E : ℤ}
    (he : E = B*b^3-a*(B-H)*(a^2-a*b+b^2)) (he' : u*E = a*H^2+b*B^2)
    (hc : IsCoprime E a) :
    E ∣ B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6 := by
  apply (hc.pow_right (n := 3)).dvd_of_dvd_mul_left
  let T := (b*B^2)^2-b*B^2*(a*H^2)+(a*H^2)^2+a^2*(B-H)*B^3
      -a*(B-H)*B*(b*B^2-a*H^2)
  refine ⟨u*T-B^5, ?_⟩
  dsimp only [T]
  linear_combination B^5*he - ((b*B^2)^2-b*B^2*(a*H^2)+(a*H^2)^2
      +a^2*(B-H)*B^3-a*(B-H)*B*(b*B^2-a*H^2))*he'

lemma bound {a b u H B E : ℤ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (hH : 0<H) (hHB : H<B) (hba : b<a)
    (he : E = B*b^3-a*(B-H)*(a^2-a*b+b^2)) (he' : u*E = a*H^2+b*B^2)
    (hd : E ∣ B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6) :
    a < u*B^4 := by
  have hB := hH.trans hHB
  have hx := sub_pos.mpr hHB
  have hy := sub_pos.mpr hba
  have hE : 0<E := by
    have h : 0<u*E := he'.symm ▸ (by positivity : 0<a*H^2+b*B^2)
    exact (mul_pos_iff_of_pos_left hu).mp h
  have hg : a*(B-H) < b*B := by
    apply lt_of_mul_lt_mul_right (a := b^2) _ (sq_nonneg b)
    nlinarith only [he,hE,show 0<a^2*(B-H)*(a-b) by positivity]
  let F := B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6
  have hp : 0<F := by
    have hh : 0<(B^5+B^3*H^2+B*H^4)*(B-H)+H^6 := by positivity
    dsimp only [F]
    nlinarith only [hh]
  have hle := Int.le_of_dvd hp hd
  let J := B*(B-H)+H^2
  have hJ : 0<J := by dsimp only [J]; positivity
  have hf : F ≤ B^4*J := by
    dsimp only [F,J]
    nlinarith only [show 0≤(B^2*H^3+H^5)*(B-H) by positivity]
  apply lt_of_mul_lt_mul_right (a := J) _ hJ.le
  calc
    a*J < u*E := by
      dsimp only [J]
      nlinarith only [mul_lt_mul_of_pos_right hg hB,he']
    _ ≤ u*(B^4*J) := mul_le_mul_of_nonneg_left (hle.trans hf) hu.le
    _ = u*B^4*J := by ring

lemma nbound {a u B n : ℤ} (ha : 0<a) (hu : 0<u) (hB : 0<B) (hn : 0<n)
    (h : a < u*B^4) (h' : n*B<u*a^2) : n^4 < u^5*a^7 := by
  apply lt_of_mul_lt_mul_right (a := a) _ ha.le
  calc
    n^4*a < n^4*(u*B^4) := mul_lt_mul_of_pos_left h (by positivity)
    _ = u*(n*B)^4 := by ring
    _ < u*(u*a^2)^4 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h' (by positivity) (by decide : 4≠0)) hu
    _ = u^5*a^7*a := by ring

private lemma reduce_frac {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    ∃ B u : ℤ, 0 < B ∧ 0 < u ∧ IsCoprime u B ∧ y*B = u*x := by
  lift x to ℕ using hx.le
  lift y to ℕ using hy.le
  let g := Nat.gcd y x
  have h1 : 0 < y := by exact_mod_cast hy
  have h2 : 0 < x := by exact_mod_cast hx
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h1
  let v := x/g
  let w := y/g
  have hxv : g*v=x := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hyw : g*w=y := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd h2 (Nat.gcd_dvd_right ..)) hg
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd h1 (Nat.gcd_dvd_left ..)) hg
  have hp : Nat.Coprime w v := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨v, w, by exact_mod_cast hv, by exact_mod_cast hw, hp.isCoprime, ?_⟩
  have he : y*v=w*x := by rw [← hyw, ← hxv]; ring
  exact_mod_cast he

/-- The divisor u is exactly the positive reduced denominator of
(k+1)/(n+1) when the parameters are positive. -/
lemma exact_denominator {n k a b c u B : ℤ}
    (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hab : IsCoprime a b) (hcop : IsCoprime u B)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5)
    (hr : (n+1)*B=u*(a^2-a*b+b^2+c)) (q : ℤ) :
    n+1 ∣ q*(k+1) ↔ u ∣ q := by
  have hs : a*n^2+b ≠ 0 := by positivity
  have hkc : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hs
    linear_combination a^2*hk-hc
  let T := a*b*(n^2-n+1)-b^2
  have h : (n+1)*(B+u*T)=u*a^2*(k+1) := by
    dsimp only [T]
    linear_combination hr-u*hkc
  constructor
  · rintro ⟨t,ht⟩
    apply hcop.dvd_of_dvd_mul_right
    refine ⟨a^2*t-q*T,?_⟩
    apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
    linear_combination q*h+u*a^2*ht
  · rintro ⟨t,rfl⟩
    have hcp : IsCoprime (a^2) (a*n^2+b) := (hab.mul_add_left_right (n^2)).pow_left
    obtain ⟨r,s,hrs⟩ := hcp
    refine ⟨r*t*(B+u*T)+s*u*t*(b*(n^4-n^3+n^2-n+1)+a*(n-1)),?_⟩
    linear_combination -r*t*h+s*u*t*hk-u*t*(k+1)*hrs


private theorem scaled_gap {n k a b c D w : ℤ} (hn : 0<n) (hk0 : 0<k)
    (ha : 0<a) (hb : 0<b) (hba : b<a) (hc : 0<c) (hab : IsCoprime a b)
    (hS : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5)
    (hD : n^7+1=D*(a*n^2+b)) (hw : 0<w) (hint : n+1 ∣ w*(k+1)) :
    D^7<n^31*w^5 := by
  have hs : 0<a*n^2+b := by positivity
  have hC : 0<a^2-a*b+b^2+c := by
    nlinarith only [hc,sq_nonneg b,mul_pos ha (sub_pos.mpr hba)]
  obtain ⟨B,u,hB,hu,hcop,hr⟩ := reduce_frac hC (show 0<n+1 by omega)
  have huw : u≤w := Int.le_of_dvd hw ((exact_denominator hn ha hb hab hcop hS hk hr w).mp hint)
  obtain ⟨hH,hnB,_,_,hcopE,hue,_⟩ := transfer hn ha hb hba hu hB hab hcop hS hr
  have hF := Fdvd rfl hue hcopE
  have hbound := bound ha hb hu hH (by have := mul_pos hu hc; omega : B-u*c<B) hba rfl hue hF
  have hnb : n^4<w^5*a^7 :=
    (nbound ha hu hB hn hbound hnB).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huw 5) (by positivity))
  have hD0 : 0<D := (mul_pos_iff_of_pos_right hs).mp (by rw [← hD]; positivity)
  have hkD : k+D*a=n^5 := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination hk-a*hD
  have hlt : D*a < n^5 := by linarith only [hk0,hkD]
  apply lt_of_mul_lt_mul_right (a:=n^4) _ (by positivity)
  calc
    D^7*n^4 < D^7*(w^5*a^7) := mul_lt_mul_of_pos_left hnb (by positivity)
    _ = (D*a)^7*w^5 := by ring
    _ < (n^5)^7*w^5 := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hlt (by positivity) (by decide : 7≠0)) (by positivity)
    _ = n^31*w^5*n^4 := by ring

-- The primitive-direction construction below adapts the proof of R4.
theorem direction_bound {n m z w : ℕ} (hn : 1 < n) (hm : n < m) (ht : m < n^3)
    (hr : n^7+1 ∣ m^7+1) (hw : 0<w) (hint : n+1 ∣ w*(m+1))
    (hzN₀ : z ∣ n^7+1) (hzy : z ∣ n^2*m+1) : z^7<n^31*w^5 := by
  let x := n^5-m
  let y := n^2*m+1
  have hn0 : 0<n := by omega
  have hn35 : n^3≤n^5 := Nat.pow_le_pow_right hn0 (by decide)
  have hxm : x+m=n^5 := Nat.sub_add_cancel (ht.le.trans hn35)
  have hx : 0<x := by dsimp [x]; omega
  have hy : 0<y := by dsimp [y]; positivity
  have hN : n^7+1=n^2*x+y := by
    dsimp [y]
    nlinarith only [Nat.mul_le_mul_left (n^2) hxm.le,Nat.mul_le_mul_left (n^2) hxm.ge]
  let D := Nat.gcd x y
  have hD : 0<D := Nat.gcd_pos_of_pos_left _ hx
  let A := x/D
  let L := y/D
  have hA : D*A=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hL : D*L=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hAp : 0<A := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hD
  have hLp : 0<L := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right ..)) hD
  have hcop : A.Coprime L := Nat.coprime_div_gcd_div_gcd hD
  have hzn : (2:ℤ)≤n := by exact_mod_cast hn
  have hzD : (0:ℤ)<D := by exact_mod_cast hD
  have hzA : (0:ℤ)<A := by exact_mod_cast hAp
  have hzN : (0:ℤ)<n := by exact_mod_cast hn0
  have hxe : (D:ℤ)*A + m=(n:ℤ)^5 := by exact_mod_cast (hA ▸ hxm)
  have hye : (D:ℤ)*L=(n:ℤ)^2*m+1 := by exact_mod_cast hL
  have hsep : (A:ℤ)*(n:ℤ)^2+L ∣ (n:ℤ)^7+1 :=
    ⟨D,by linear_combination -(n:ℤ)^2*hxe-hye⟩
  have hcoord : (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)=(L:ℤ)*(n:ℤ)^5-A := by
    linear_combination L*hxe-A*hye
  have ht' : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast ht
  have hm0 : (0:ℤ) < m := by exact_mod_cast (hn0.trans hm)
  have htr : (D:ℤ)*A<(n:ℤ)^5 := by linarith only [hxe,hm0]
  have hlarge : (n:ℤ)<(A:ℤ)^2 := by
    by_cases hAn : n≤A
    · have hz : (n:ℤ)≤A := by exact_mod_cast hAn
      nlinarith only [hz,hzn,mul_nonneg (show 0≤(A:ℤ)-2 by omega) hzA.le]
    have hAn' : A<n := by omega
    have hheight := OMA.R_oeis_a066023_R4.primitive_height hn hAp hLp hcop hAn' hsep hcoord hr
    have hLA : L≤A := by
      by_contra! hlt
      have hdiff : (A:ℤ)+1≤L := by exact_mod_cast hlt
      have hA' : (A:ℤ)≤n := by exact_mod_cast hAn'.le
      have hDlo := mul_le_mul_of_nonneg_left hA' hzD.le
      have hDhi := mul_le_mul_of_nonneg_left hdiff hzD.le
      have hN3 : (n:ℤ)^3≤(n:ℤ)^4 := pow_le_pow_right₀ (by omega) (by decide)
      have hN5 : (n:ℤ)^3+(n:ℤ)^4≤(n:ℤ)^5 := by
        nlinarith only [hN3,mul_nonneg (show (0:ℤ)≤n-2 by omega) (pow_nonneg hzN.le 4)]
      have hM : (m:ℤ)+1≤(n:ℤ)^3 := by omega
      have hDL : (D:ℤ)<(n:ℤ)^3 := by
        nlinarith only [hDhi,hxe,hye,mul_le_mul_of_nonneg_left hM (sq_nonneg (n:ℤ)),ht',
          show (1:ℤ)≤(n:ℤ)^2 by nlinarith only [hzn,sq_nonneg ((n:ℤ)-1)]]
      nlinarith only [hDlo,hxe,ht',hN5,mul_lt_mul_of_pos_right hDL hzN]
    have hLA' : (L:ℤ)≤A := by exact_mod_cast hLA
    have hbound := hheight.trans_le (pow_le_pow_left₀ (by positivity) hLA' 3)
    by_contra! h
    nlinarith only [hbound,mul_le_mul_of_nonneg_right h hzA.le]


  have hzx : z ∣ x := by
    have hh : (z:ℤ) ∣ (x:ℤ) := by
      obtain ⟨j,hj⟩ := (show (z:ℤ) ∣ (n:ℤ)^7+1 by exact_mod_cast hzN₀)
      obtain ⟨l,hl⟩ := (show (z:ℤ) ∣ (n:ℤ)^2*m+1 by exact_mod_cast hzy)
      have hx' : (x:ℤ)+m=(n:ℤ)^5 := by exact_mod_cast hxm
      refine ⟨(n:ℤ)^5*l-m*j, ?_⟩
      linear_combination hx'+(n:ℤ)^5*hl-m*hj
    exact_mod_cast hh
  have hzle : z ≤ D := Nat.le_of_dvd hD (Nat.dvd_gcd hzx hzy)
  refine (Nat.pow_le_pow_left hzle 7).trans_lt ?_
  suffices hh : (D:ℤ)^7<(n:ℤ)^31*(w:ℤ)^5 by exact_mod_cast hh
  by_cases hcase : A<n
  · have hb : (0:ℤ)<L := by exact_mod_cast hLp
    have hAn : (A:ℤ)<n := by exact_mod_cast hcase
    have hcoord' : (m:ℤ)*((A:ℤ)*n^2+L)+A=(L:ℤ)*n^5 := by linarith only [hcoord]
    have hNs : (n:ℤ)^7+1=(D:ℤ)*((A:ℤ)*n^2+L) := by
      linear_combination -(n:ℤ)^2*hxe-hye
    have hba := order_parameters hzn hzA hb hcop.isCoprime hAn hlarge hcoord' ht'
    have hHt := OMA.R_oeis_a066023_R4.primitive_height hn hAp hLp hcop hcase hsep hcoord hr
    obtain ⟨c,hc,hcS⟩ := carry hzN hzA hb hAn hHt hsep
    exact scaled_gap hzN hm0 hzA hb hba hc hcop.isCoprime hcS hcoord' hNs
      (by exact_mod_cast hw) (by exact_mod_cast hint)
  · have hAn : (n:ℤ)≤A := by exact_mod_cast (show n≤A by omega)
    have h4 : (D:ℤ)<(n:ℤ)^4 := by
      by_contra! h
      nlinarith only [htr,mul_le_mul_of_nonneg_left hAn hzD.le,
        mul_le_mul_of_nonneg_right h hzN.le]
    calc
      (D:ℤ)^7 < ((n:ℤ)^4)^7 := pow_lt_pow_left₀ h4 hzD.le (by decide : 7≠0)
      _ = (n:ℤ)^28 := by ring
      _ ≤ (n:ℤ)^31 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ (n:ℤ)^31*(w:ℤ)^5 := by
        have hw1 : (1:ℤ) ≤ w := by exact_mod_cast hw
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1)

/-- Every interior candidate with shifted denominator u
would force this upper bound on every cyclotomic prime power. -/
theorem scaled_exclusion {n m g u v p e : ℕ} (hn : 1 < n) (hl : n < m) (ht : m < n^3)
    (hp : p.Prime) (hF : (p:ℤ)^e ∣ (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)
    (hnu : n+1 = g*u) (hmv : m+1 = g*v)
    (hd : n^7+1 ∣ m^7+1) : (p^e)^7 < n^24*u^12 := by
  by_contra! hsize
  have hu : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp at hnu)
  have hn' : (n:ℤ)+1=(g:ℤ)*u := by exact_mod_cast hnu
  have hm' : (m:ℤ)+1=(g:ℤ)*v := by exact_mod_cast hmv
  have hh : u*n^3 < p^e := by
    by_contra! h
    have hs : (p^e)^7 < n^24*u^12 := calc
      (p^e)^7 ≤ (u*n^3)^7 := Nat.pow_le_pow_left h 7
      _ = n^21*u^7 := by ring
      _ < n^24*u^7 := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hn (by decide)) (by positivity)
      _ ≤ n^24*u^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (by decide))
    omega
  have hW := projective_large_label hn hl ht hnu hmv hd hp hF
    (by exact_mod_cast hh)
  let z := g*p^e
  have hzN : z ∣ n^7+1 := by
    have hz : (g:ℤ)*(p:ℤ)^e ∣ (n:ℤ)^7+1 := by
      obtain ⟨r,hr⟩ := hF
      refine ⟨u*r,?_⟩
      rw [← split7,hr,hn']
      ring
    unfold z
    exact_mod_cast hz
  have hzy : z ∣ n^2*m+1 := by
    have hz : (g:ℤ)*(p:ℤ)^e ∣ (n:ℤ)^2*m+1 := by
      obtain ⟨r,hr⟩ := hW
      refine ⟨r,?_⟩
      linear_combination (g:ℤ)*hr+(n:ℤ)^2*hm'-((n:ℤ)-1)*hn'
    unfold z
    exact_mod_cast hz
  have hint : n+1 ∣ u*(m+1) := ⟨v, by rw [hnu,hmv]; ring⟩
  have hup := direction_bound hn hl ht hd hu hint hzN hzy
  have hlow : n^31*u^5 ≤ z^7 := calc
    n^31*u^5 = n^7*(n^24*u^5) := by ring
    _ ≤ (g*u)^7*(n^24*u^5) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 7)
    _ = g^7*(n^24*u^12) := by ring
    _ ≤ g^7*(p^e)^7 := Nat.mul_le_mul_left _ hsize
    _ = z^7 := by unfold z; ring
  omega

/-- A cyclotomic prime power above the threshold rules out every
interior solution with integral shifted ratio. -/
theorem integral_exclusion {n m p e : ℕ} (hn : 1 < n) (hl : n < m) (ht : m < n^3)
    (hp : p.Prime) (hF : (p:ℤ)^e ∣ (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)
    (hsize : n^24 ≤ (p^e)^7) (hint : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1) : False := by
  obtain ⟨v,hv⟩ := hint
  have h := scaled_exclusion hn hl ht hp hF (u:=1) (g:=n+1) (by simp) hv hd
  simp only [one_pow,mul_one] at h
  exact h.not_ge hsize

/-- A criterion allowing a totient condition on only a divisor g of n+1.
The complementary factor u enters the threshold on the prime power. -/
theorem cube_divisor {n g u p e : ℕ} (hn : 1 < n) (hnu : n+1=g*u)
    (htot : ¬ 7 ∣ g.totient) (hp : p.Prime)
    (hF : (p:ℤ)^e ∣ (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)
    (hsize : n^24*u^12 ≤ (p^e)^7) : OMA.S_oeis_a066023.a n = n^3 := by
  apply cube_of_no_interior hn
  intro m hl ht hd
  have hint : g ∣ m+1 := by
    by_contra hbad
    exact htot (torsion ⟨u,hnu⟩ hd hbad)
  obtain ⟨v,hv⟩ := hint
  exact (scaled_exclusion hn hl ht hp hF hnu hv hd).not_ge hsize

/-- The OEIS cube formula under a totient and a cyclotomic divisor condition. -/
theorem cube {n : ℕ} (hn : 1 < n) (htot : ¬ 7 ∣ (n+1).totient)
    (h : ∃ p e : ℕ, p.Prime ∧ (p:ℤ)^e ∣ (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 ∧
      n^24 ≤ (p^e)^7) : OMA.S_oeis_a066023.a n = n^3 := by
  obtain ⟨p,e,hp,hF,hsize⟩ := h
  exact cube_divisor hn (u:=1) (g:=n+1) (by simp) htot hp hF (by simpa using hsize)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private lemma prime246 : Nat.Prime 179376737 := by norm_num

/-- This divisor satisfies the new threshold even though
the bound with exponent 9/2 on the full divisor does not exclude it. -/
theorem cube246 : OMA.S_oeis_a066023.a 246 = 14886936 ∧
    (247*179376737 : ℕ)^2 < 246^9 := by
  have ht : ¬ 7 ∣ (246+1).totient := by
    rw [show (246+1:ℕ)=13*19 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 13 19),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 19)]
    norm_num
  have h := cube (by decide : 1 < 246) ht
    ⟨179376737,1,prime246,by norm_num,by norm_num⟩
  refine ⟨?_, by norm_num⟩
  rw [h]
  norm_num

end A066023Family

#print axioms A066023Family.cube
#print axioms A066023Family.cube246

#print axioms A066023Family.scaled_exclusion
#print axioms A066023Family.cube_divisor
