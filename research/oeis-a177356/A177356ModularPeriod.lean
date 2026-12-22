import OMAStatements.S_oeis_a177356

/-! Quotient digits of the running-modulus recurrence, OEIS A177356.
A positive orbit cannot have eventually periodic digits even after reduction
modulo any integer greater than one. All indices in the definitions are
elapsed times. The physical row of the state at time i is n+i. -/

namespace RumorPeriod
open OMA.S_oeis_a177356 (rumorSeq)

def digit (b n z i : ℕ) : ℕ :=
  b * rumorSeq b n z i / (i+1+n)

def word (b : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b * word b d i t + d (i+t)

def weight (b : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b * weight b d i t + (t+1) * d (i+t)

variable {b n z i t : ℕ}

private theorem state_lt (hi : 0 < i) : rumorSeq b n z i < i+n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [rumorSeq]
  exact Nat.mod_lt _ (by omega)

private theorem digit_lt (hb : 1 < b) (hi : 0 < i) : digit b n z i < b := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1+n)).mpr
  have h := state_lt (b:=b) (n:=n) (z:=z) hi
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

private theorem step (b n z i : ℕ) :
    rumorSeq b n z (i+1) + (i+1+n) * digit b n z i = b * rumorSeq b n z i := by
  rw [rumorSeq, digit, Nat.mod_add_div]

theorem unroll (b n z i t : ℕ) :
    b^t * rumorSeq b n z i =
      (i+n)*word b (digit b n z) i t + weight b (digit b n z) i t +
        rumorSeq b n z (i+t) := by
  induction t with
  | zero => simp [word,weight]
  | succ t ih =>
    rw [pow_succ',mul_assoc,ih,word,weight,← Nat.add_assoc i t 1]
    have e := step b n z (i+t)
    nlinarith only [e]

private theorem limits (hb : 1 < b) (hi : 0 < i) (t : ℕ) (n z : ℕ) :
    let A := word b (digit b n z) i t
    let G := weight b (digit b n z) i t
    A < b^t ∧ A ≤ G ∧ (b-1)*(G+t)+1 ≤ b^t+(b-1)*A := by
  let a := b-1
  have eq : b = a+1 := by dsimp [a]; omega
  induction t with
  | zero => simp [word,weight]
  | succ t ih =>
    dsimp only at ih ⊢
    obtain ⟨hA,hG,hW⟩ := ih
    have hd := digit_lt (n:=n) (z:=z) hb (by omega : 0 < i+t)
    rw [word,weight,pow_succ']
    refine ⟨?_,?_,?_⟩
    · have e := Nat.mul_le_mul_left b hA
      rw [Nat.mul_succ] at e
      omega
    · have e := Nat.mul_le_mul_left b hG
      rw [Nat.succ_mul]
      omega
    · change a * _ + 1 ≤ _ + a * _
      change a * _ + 1 ≤ _ + a * _ at hW
      have bnd := Nat.mul_le_mul_left (a*t) (show digit b n z (i+t) ≤ a by omega)
      have scaled := Nat.mul_le_mul_left b hW
      change a * (b * weight b (digit b n z) i t + (t+1) * digit b n z (i+t) + (t+1)) + 1 ≤
        b*b^t + a*(b * word b (digit b n z) i t + digit b n z (i+t))
      generalize word b (digit b n z) i t = A, weight b (digit b n z) i t = G,
        digit b n z (i+t) = D, b^t = B at scaled bnd ⊢
      rw [eq] at scaled ⊢
      nlinarith only [scaled,bnd]

private theorem incoming (b n z j u : ℕ) (h : j+1+n = b*u) :
    ∃ v, rumorSeq b n z (j+1) = b*v ∧ v + u * digit b n z j = rumorSeq b n z j := by
  have e := step b n z j
  rw [h, mul_assoc] at e
  have le : u * digit b n z j ≤ rumorSeq b n z j := by
    have hb : 0 < b := by by_contra! hh; simp [show b = 0 by omega] at h
    apply le_of_mul_le_mul_left _ hb
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le le
  refine ⟨v,?_,by omega⟩
  rw [hv, mul_add] at e
  omega

private theorem between {A G Y L B b : ℕ} (hb : 1 < b)
    (hA : A < B) (hW : (b-1)*(G+L)+1 ≤ B+(b-1)*A)
    (hY : Y < b*B+L) : Y+G < 2*(b*B) := by
  have e : G+L < B+A := by
    have h := Nat.mul_le_mul_right B (by omega : 1 ≤ b-1)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (b-1))
    rw [mul_add _ B A]
    omega
  have h := Nat.mul_le_mul_right B hb
  nlinarith only [hA,e,hY,h]

/-- At row b^(L+1) with a positive endpoint, the next L digits encode X/b - 1. -/
theorem power_word (hb : 1 < b) (hi : 0 < i)
    (hM : i+n = b*b^t) (hy : 0 < rumorSeq b n z (i+t)) :
    rumorSeq b n z i = b*(word b (digit b n z) i t + 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [Nat.succ_eq_add_one] at hy hM ⊢
  obtain ⟨v,hv,_⟩ := incoming b n z j _ hM
  have e := unroll b n z (j+1) t
  rw [hM,hv,← mul_assoc, mul_comm (b^t) b] at e
  obtain ⟨hA,_,hW⟩ := limits hb (by omega : 0 < j+1) t n z
  have hY := state_lt (b:=b) (n:=n) (z:=z) (by omega : 0 < j+1+t)
  have bound := between hb hA hW (show rumorSeq b n z (j+1+t) < b*b^t+t by omega)
  rw [hv]
  congr 1
  apply le_antisymm
  · by_contra! big
    have r := Nat.mul_le_mul_left (b*b^t) big
    simp only [Nat.mul_succ] at r
    omega
  · by_contra! small
    have r := Nat.mul_le_mul_left (b*b^t)
      (show v ≤ word b (digit b n z) (j+1) t by omega)
    omega

/-- The two incoming steps before a power of the base impose a carry
between quotient digits at distance t+2. -/
theorem power_carry (hb : 1 < b)
    (hM : i+2+n = b*b^(t+1)) (hy : 0 < rumorSeq b n z (i+2+(t+1))) :
    digit b n z (i+(t+2)) + 1 ≡ digit b n z i [MOD b] := by
  have e := power_word hb (by omega : 0 < i+2) hM hy
  obtain ⟨v,hv,hs⟩ := incoming b n z (i+1) _ hM
  rw [hv] at e
  have ev := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) e
  rw [ev, word, show i+2+t=i+(t+2) by omega, pow_succ'] at hs
  have base := step b n z i
  have rel : digit b n z (i+(t+2)) + 1 +
      b * (word b (digit b n z) (i+2) t +
        b^t * digit b n z (i+1) + b^(t+1) * digit b n z i) =
      digit b n z i + b * rumorSeq b n z i := by
    have hm := congrArg (fun u => u * digit b n z i) hM
    nlinarith only [hs,base,hm]
  have h := congrArg (fun x => x % b) rel
  simpa [Nat.ModEq] using h

private theorem indivisible {a p u v w B G Y L : ℕ}
    (ha : b = a+1) (hb : 1 < b) (hp : 1 < p)
    (hB : B = 1+p*a*u) (hA : p*v < B) (hG : p*v ≤ G)
    (hW : a*(G+L)+1 ≤ B+a*(p*v))
    (hY : Y < b*u+L) (hy : 0 < Y)
    (h : B*(b*w) = b*u*(p*v)+G+Y) : False := by
  have apos : 0 < a := by omega
  have pa : b ≤ p*a := by nlinarith
  have vub : v ≤ a*u := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < p)
    rw [← mul_assoc]
    omega
  have low : b*v < a*(G+Y) := by
    nlinarith only [Nat.mul_le_mul_right v pa, Nat.mul_le_mul_left a hG,
      Nat.mul_pos apos hy]
  have high : a*(G+Y) < b*v+b*B := by
    have r : a*(p*v)+b*(a*u) ≤ b*v+a*(p*a*u) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le vub
      have eq := congrArg (fun k => (p*a)*k) hd
      have eq' := congrArg (fun k => b*k) hd
      nlinarith only [eq, eq', Nat.mul_le_mul_right d pa]
    have e : b*B = B+a+a*(p*a*u) := by rw [ha,hB]; ring
    nlinarith only [hW, Nat.mul_le_mul_left a hY.le, r, e, apos]
  have eq : b*B*(a*w) + b*v = b*B*v + a*(G+Y) := by
    have e := congrArg (fun k => k * (b*v)) hB
    have f := congrArg (fun k => k * a) h
    nlinarith only [e,f]
  rcases le_or_gt (a*w) v with le|gt
  · have := Nat.mul_le_mul_left (b*B) le
    omega
  · have r := Nat.mul_le_mul_left (b*B) gt
    rw [Nat.mul_succ] at r
    omega

/-- If p(b-1) divides b^t-1, there is a second distinguished starting
row on which a positive endpoint forbids a multiple of p as a word. -/
theorem scaled_word {p u : ℕ} (hb : 1 < b) (hp : 1 < p) (hi : 0 < i)
    (hB : b^t = 1+p*(b-1)*u) (hM : i+n = b*u)
    (hy : 0 < rumorSeq b n z (i+t)) :
    ¬ p ∣ word b (digit b n z) i t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [Nat.succ_eq_add_one] at hy hM ⊢
  obtain ⟨w,hw,_⟩ := incoming b n z j u hM
  obtain ⟨hA,hG,hW⟩ := limits hb (by omega : 0 < j+1) t n z
  have hY := state_lt (b:=b) (n:=n) (z:=z) (by omega : 0 < j+1+t)
  have h := unroll b n z (j+1) t
  rintro ⟨v,hv⟩
  rw [hv] at hA hG hW
  rw [hw,hM,hv] at h
  exact indivisible (by omega : b = b-1+1) hb hp hB hA hG hW (by omega) hy h

theorem append_word (b : ℕ) (d : ℕ → ℕ) (i r k : ℕ) :
    word b d i (r+k) = b^k * word b d i r + word b d (i+r) k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [← Nat.add_assoc r k 1,word,ih,word,pow_succ',Nat.add_assoc i r k]
    ring

private theorem repeat_digit {d : ℕ → ℕ} {h s T : ℕ}
    (hp : ∀ j ≥ T, d (j+h) ≡ d j [MOD s])
    (hi : T ≤ i) (k : ℕ) : d (i+h*k) ≡ d i [MOD s] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (hp _ (by omega)).trans ih

/-- A periodic reduction together with b^H = 1 mod p makes the word of
p consecutive H-digit blocks divisible by p. -/
theorem repeat_word {d : ℕ → ℕ} {h p T H : ℕ}
    (hp : ∀ j ≥ T, d (j+h) ≡ d j [MOD p])
    (hi : T ≤ i) (div : h ∣ H) (he : b^H ≡ 1 [MOD p]) :
    p ∣ word b d i (H*p) := by
  have shifted (k r : ℕ) : word b d (i+H*k) r ≡ word b d i r [MOD p] := by
    induction r with
    | zero => simp [word,Nat.ModEq]
    | succ r ih =>
      rw [word,word,show i+H*k+r = i+r+H*k by omega]
      obtain ⟨m,hm⟩ := dvd_mul_of_dvd_left div k
      have hr := repeat_digit hp (by omega : T ≤ i+r) m
      rw [← hm] at hr
      exact (ih.mul_left b).add hr
  have multi (k : ℕ) : word b d i (H*k) ≡ k*word b d i H [MOD p] := by
    induction k with
    | zero => simp [word,Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ,append_word,Nat.succ_mul]
      simpa only [one_mul] using (he.mul ih).add (shifted k H)
  exact ((multi p).dvd_iff (dvd_refl p)).mpr (dvd_mul_right _ _)

private theorem grow (hb : 1 < b) (k : ℕ) : k < b^k :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb _)

private theorem bad_divisor {h p T : ℕ}
    (hb : 1 < b) (hh : 0 < h) (hp : 1 < p) (dv : p ∣ b)
    (period : ∀ j ≥ T, digit b n z (j+h) ≡ digit b n z j [MOD p])
    (alive : ∀ k, 0 < rumorSeq b n z k) : False := by
  let k := n+T+3
  have large : n+T+3 ≤ h*k := by
    have := Nat.mul_le_mul_right k hh
    simpa [k] using this
  obtain ⟨t,ht⟩ : ∃ t, h*k=t+2 := ⟨h*k-2,by omega⟩
  have big : n+T+2 ≤ b*b^(t+1) := by
    rw [← pow_succ']
    have := grow hb (t+1+1)
    omega
  obtain ⟨j,hj⟩ : ∃ j, j+2+n=b*b^(t+1) ∧ T ≤ j :=
    ⟨b*b^(t+1)-(n+2),by omega⟩
  have carry := Nat.ModEq.of_dvd dv (power_carry hb hj.1 (alive _))
  have r := repeat_digit period hj.2 k
  rw [ht] at r
  have e := carry.trans r.symm
  have one : p ∣ 1 := Nat.add_modEq_left_iff.mp e
  have := Nat.dvd_one.mp one
  omega

private theorem bad_coprime {h p T : ℕ}
    (hb : 1 < b) (hh : 0 < h) (hp : 1 < p) (cop : b.Coprime p)
    (period : ∀ j ≥ T, digit b n z (j+h) ≡ digit b n z j [MOD p])
    (alive : ∀ k, 0 < rumorSeq b n z k) : False := by
  let q := p*(b-1)
  have hq : 0 < q := Nat.mul_pos (by omega) (by omega)
  have cq : b.Coprime q :=
    cop.mul_right ((Nat.coprime_self_sub_right (by omega : 1 ≤ b)).mpr (by simp))
  let k := q*(n+T+1)+1
  let H := q.totient*(h*k)
  have ht : 0 < q.totient := Nat.totient_pos.mpr hq
  have high : q*(n+T+1) < H*p := by
    have h₁ := Nat.mul_le_mul_right k hh
    have h₂ := Nat.mul_le_mul_right (h*k) ht
    have h₃ := Nat.mul_le_mul_left H (show 1 ≤ p by omega)
    dsimp [H,k] at h₁ h₂ h₃ ⊢
    omega
  have pow : b^H ≡ 1 [MOD q] := by
    rw [show H = q.totient*(h*k) from rfl,pow_mul]
    simpa using (Nat.ModEq.pow_totient cq).pow (h*k)
  have pow' : 1 ≡ b^(H*p) [MOD q] := by
    rw [pow_mul]
    simpa using (pow.pow p).symm
  have size := grow hb (H*p)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ b^(H*p))).mp pow'
  have huge : n+T+1 ≤ u := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hq
    omega
  have big : n+T+1 ≤ b*u := by
    have := Nat.mul_le_mul_right u hb
    omega
  let j := b*u-n
  have hj : 0 < j ∧ T ≤ j ∧ j+n=b*u := by dsimp [j]; omega
  have rep := repeat_word period hj.2.1
    (show h ∣ H from dvd_mul_of_dvd_right (dvd_mul_right h k) _)
    (Nat.ModEq.of_dvd (show p ∣ q from dvd_mul_right _ _) pow)
  exact scaled_word hb hp hj.1 hu hj.2.2 (alive _) rep

/-- Termination whenever any modular projection of the quotient sequence
is eventually periodic. The initial state need not be in range. -/
theorem hit_of_periodic_mod {s h T : ℕ}
    (hb : 1 < b) (hs : 1 < s) (hh : 0 < h)
    (period : ∀ j ≥ T, digit b n z (j+h) ≡ digit b n z j [MOD s]) :
    ∃ k, rumorSeq b n z k = 0 := by
  by_contra hno
  have alive (k : ℕ) : 0 < rumorSeq b n z k := Nat.pos_of_ne_zero fun e => hno ⟨k,e⟩
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
  have per (j : ℕ) (hj : T ≤ j) := Nat.ModEq.of_dvd dv (period j hj)
  by_cases hpb : p ∣ b
  · exact bad_divisor hb hh hp.one_lt hpb per alive
  · exact bad_coprime hb hh hp.one_lt (hp.coprime_iff_not_dvd.mpr hpb).symm per alive


/-! Two further consequences for the alphabet on every surviving tail. -/

private theorem low_code {r : ℕ} (ha : b = r+2)
    (h : ∀ k < t, digit b n z (i+k) ≤ r) :
    (r+1) * word b (digit b n z) i t + r ≤ r * b^t := by
  induction t with
  | zero => simp [word]
  | succ k ih =>
    have e := Nat.mul_le_mul_left b (ih (fun j hj => h j (by omega)))
    have f := Nat.mul_le_mul_left (r+1) (h k (by omega))
    rw [word,pow_succ']
    nlinarith only [e,f,congrArg (fun x => r*x) ha]

/-- Each full block of L exits beginning at row b^L contains a maximal
digit, provided the state at its end is positive. -/
theorem max_in_block (hb : 1 < b) (hi : 0 < i)
    (hM : i+n = b^(t+1)) (hy : 0 < rumorSeq b n z (i+(t+1))) :
    ∃ j ≤ t, digit b n z (i+j) = b-1 := by
  by_contra! no
  obtain ⟨r,hr⟩ : ∃ r, b=r+2 := ⟨b-2,by omega⟩
  have small (k : ℕ) (hk : k < t+1) : digit b n z (i+k) ≤ r := by
    have := no k (by omega)
    have := digit_lt (n:=n) (z:=z) hb (by omega : 0 < i+k)
    omega
  have hlow := low_code hr small
  obtain ⟨_,_,hw⟩ := limits hb hi (t+1) n z
  rw [show b-1=r+1 by omega] at hw
  have lim : weight b (digit b n z) i (t+1)+(t+1) < b^(t+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r+1))
    rw [add_mul r 1 (b^(t+1)),one_mul]
    omega
  have up := state_lt (n:=n) (b:=b) (z:=z) (by omega : 0 < i+(t+1))
  have e := unroll b n z i (t+1)
  rw [hM] at e
  have eq : rumorSeq b n z i = word b (digit b n z) i (t+1)+1 := by
    apply le_antisymm
    · by_contra! big
      have l := Nat.mul_le_mul_left (b^(t+1)) big
      simp only [Nat.mul_succ] at l
      omega
    · by_contra! lt
      have l := Nat.mul_le_mul_left (b^(t+1))
        (show rumorSeq b n z i ≤ word b (digit b n z) i (t+1) by omega)
      omega
  have dv : b ∣ rumorSeq b n z i := by
    obtain ⟨j,hj⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    rw [hj] at hM ⊢
    rw [pow_succ'] at hM
    obtain ⟨v,hv,_⟩ := incoming b n z j _ hM
    exact ⟨v,hv⟩
  rw [eq,word,add_assoc] at dv
  have ed : b ∣ digit b n z (i+t)+1 := by
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp dv
  have := Nat.le_of_dvd (by omega) ed
  have := small t (by omega)
  omega

/-- A tail of digits at least r forces a strict lower bound on the state.
Otherwise the deficit grows by at least a factor b at each further step. -/
private theorem state_lower {a r : ℕ} (hb : b = a+1) (ha : a = r+1)
    (hr : 0 < r) (hd : ∀ k ≥ i, r ≤ digit b n z k) :
    r*(i+n)+a ≤ a * rumorSeq b n z i := by
  by_contra! bad
  have step' (j : ℕ) (hj : i ≤ j) (D : ℕ)
      (hD : a * rumorSeq b n z j + D ≤ r*(j+n+1)) :
      a * rumorSeq b n z (j+1) + (b*D+r) ≤ r*(j+1+n+1) := by
    have e := congrArg (fun y => a*y) (step b n z j)
    have bound := Nat.mul_le_mul_left (a*(j+1+n)) (hd _ hj)
    have f := Nat.mul_le_mul_left b hD
    generalize rumorSeq b n z (j+1) = X, rumorSeq b n z j = Y,
      digit b n z j = d at e bound f ⊢
    rw [hb] at e f ⊢
    nlinarith only [e,bound,f]
  have exp (k : ℕ) : a * rumorSeq b n z (i+1+k) + b^k*r ≤ r*(i+1+k+n+1) := by
    induction k with
    | zero =>
      have e := step' i le_rfl 0 (by nlinarith)
      simpa using e
    | succ k ih =>
      have e := step' (i+1+k) (by omega) _ ih
      rw [← Nat.add_assoc _ k 1,pow_succ',mul_assoc b]
      omega
  have linear (k : ℕ) : 2*k+1 ≤ b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      nlinarith only [ih,Nat.mul_le_mul_right (b^k) (by omega : 3 ≤ b)]
  let k := i+n+3
  have low : i+1+k+n+1 < b^k := by have := linear k; dsimp [k] at this ⊢; omega
  have e := Nat.mul_lt_mul_of_pos_right low hr
  have f := exp k
  rw [mul_comm r] at f
  omega

private theorem high_code {a r : ℕ} (hb : b = a+1) (_ha : a = r+1)
    (hd : ∀ k ≥ i, r ≤ digit b n z k) (t : ℕ) :
    let A := word b (digit b n z) i t
    let G := weight b (digit b n z) i t
    r*b^t ≤ a*A+r ∧ a*(a*A)+r*b^t ≤ a*(a*G+r*t)+r := by
  induction t with
  | zero => simp [word,weight]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [word,weight,pow_succ']
    have h := hd (i+t) (by omega)
    have e := Nat.mul_le_mul_left b ih.1
    have f := Nat.mul_le_mul_left b ih.2
    generalize word b (digit b n z) i t = A, weight b (digit b n z) i t = G,
      digit b n z (i+t) = D, b^t = B at h e f ⊢
    rw [hb] at e f ⊢
    constructor
    · nlinarith only [e,Nat.mul_le_mul_left a h]
    · nlinarith only [f,Nat.mul_le_mul_left (a*a*t) h]

private theorem incompatible {r a u w B Y L G A : ℕ}
    (hb : b = a+1) (ha : a = r+1) (hr : 0 < r)
    (hB : B = 1+a*a*u) (hA : A < B)
    (hW : a*(G+L)+1 ≤ B+a*A) (hY : Y < b*u+L)
    (hAL : r*B ≤ a*A+r) (hGL : a*(a*A)+r*B ≤ a*(a*G+r*L)+r)
    (hYL : r*(b*u+L)+a ≤ a*Y)
    (h : B*(b*w) = b*u*A+G+Y) : False := by
  have aq : b ≤ a*a := by nlinarith
  have al : r*a*u ≤ A := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < a)
    have e := congrArg (fun x => r*x) hB
    nlinarith only [e,hAL]
  have low : b*A+b*B*r < a*a*(G+Y) := by
    have e' : a*a*(r*a*u)+b*A ≤ a*a*A+b*(r*a*u) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le al
      rw [hd]
      nlinarith only [Nat.mul_le_mul_right d aq]
    have f := Nat.mul_le_mul_left a hYL
    rw [hB] at hGL ⊢
    rw [hb] at f e' ⊢
    rw [ha] at f e' hGL ⊢
    nlinarith only [hGL,f,e']
  have high : a*a*(G+Y) < b*A+b*B*a := by
    have e' : a*a*A+b*(a*a*u) ≤ a*a*(a*a*u)+b*A := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show A ≤ a*a*u by omega)
      rw [hd]
      nlinarith only [Nat.mul_le_mul_right d aq]
    have f := Nat.mul_le_mul_left a hW
    have g := Nat.mul_le_mul_left (a*a) hY.le
    rw [hB] at f ⊢
    rw [hb] at g e' ⊢
    nlinarith only [e',f,g,show 0 < a by omega]
  have eq : b*B*(a*a*w) + b*A = b*B*A + a*a*(G+Y) := by
    have e := congrArg (fun x => x * (b*A)) hB
    have f := congrArg (fun x => x * (a*a)) h
    nlinarith only [e,f]
  rcases le_or_gt (a*a*w) (A+r) with le|gt
  · have e := Nat.mul_le_mul_left (b*B) le
    rw [mul_add] at e
    omega
  · have e := Nat.mul_le_mul_left (b*B) (show A+a ≤ a*a*w by omega)
    rw [mul_add] at e
    omega

/-- Digits at most b-3 occur arbitrarily late. -/
theorem recurrent_small (hb : 3 ≤ b) (T : ℕ) (n z : ℕ) :
    ∃ j ≥ T, digit b n z j + 2 < b := by
  by_contra! high
  let a := b-1
  let r := b-2
  have ba : b = a+1 := by dsimp [a]; omega
  have ar : a = r+1 := by dsimp [a,r]; omega
  have hr : 0 < r := by omega
  have hq : 0 < a*a := Nat.mul_pos (by omega) (by omega)
  have ca : b.Coprime a := (Nat.coprime_self_sub_right (by omega : 1 ≤ b)).mpr (by simp)
  let k := a*a*(T+n+1)+1
  let L := (a*a).totient*k
  have hL : a*a*(T+n+1) < L := by
    have ht := Nat.totient_pos.mpr hq
    have e := Nat.mul_le_mul_right k ht
    dsimp [k] at e
    dsimp [L,k]
    omega
  have size := grow (by omega : 1 < b) L
  have pow : 1 ≡ b^L [MOD a*a] := by
    rw [show L=(a*a).totient*k from rfl,pow_mul]
    simpa using ((Nat.ModEq.pow_totient (ca.mul_right ca)).pow k).symm
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ b^L)).mp pow
  have huge : T+n+1 ≤ u := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hq
    omega
  have big : T+n+1 ≤ b*u := by
    have := Nat.mul_le_mul_right u hb
    omega
  obtain ⟨j,hj,hM⟩ : ∃ j, T ≤ j+1 ∧ j+1+n=b*u :=
    ⟨b*u-(n+1),by omega⟩
  obtain ⟨w,hw,_⟩ := incoming b n z j u hM
  have hd (i : ℕ) (hi : j+1 ≤ i) : r ≤ digit b n z i := by
    have := high i (by omega)
    omega
  have hYL := state_lower ba ar hr (fun k hk => hd k (show j+1 ≤ k from
    le_trans (Nat.le_add_right (j+1) L) hk))
  rw [show j+1+L+n=b*u+L by omega] at hYL
  have hY := state_lt (b:=b) (n:=n) (z:=z) (by omega : 0 < j+1+L)
  obtain ⟨hA,_,hW⟩ := limits (by omega : 1 < b) (by omega : 0 < j+1) L n z
  obtain ⟨hAL,hGL⟩ := high_code ba ar hd L
  have h := unroll b n z (j+1) L
  rw [hM,hw] at h
  exact incompatible ba ar hr hu hA hW (by omega) hAL hGL hYL h

/-- Every tail of a surviving orbit in base at least three contains
three strictly ordered digits, the largest being b-1. -/
theorem three_digits (hb : 3 ≤ b) (alive : ∀ j, 0 < rumorSeq b n z j) (T : ℕ) :
    ∃ i ≥ T, ∃ j ≥ T, ∃ k ≥ T, digit b n z i < digit b n z j ∧
      digit b n z j < digit b n z k ∧ digit b n z k = b-1 := by
  let t := T+n+1
  have big : T+n+1 < b^(t+1) := by
    have := grow (by omega : 1 < b) (t+1)
    dsimp [t] at this ⊢
    omega
  let m := b^(t+1)-n
  have hm : 0 < m ∧ T ≤ m ∧ m+n=b^(t+1) := by dsimp [m]; omega
  obtain ⟨k,_,hk⟩ := max_in_block (by omega : 1 < b) hm.1 hm.2.2 (alive _)
  obtain ⟨i,hi,hsmall⟩ := recurrent_small hb (T+1) n z
  let x := digit b n z i
  let s := b-1-x
  have hs : 1 < s := by dsimp [s,x]; omega
  by_cases other : ∃ j ≥ T+1, digit b n z j ≠ x ∧ digit b n z j ≠ b-1
  · obtain ⟨j,hj,hx,hy⟩ := other
    have hlt := digit_lt (n:=n) (z:=z) (by omega : 1 < b) (by omega : 0 < j)
    dsimp [x] at hx
    rcases lt_or_gt_of_ne hx with lt|gt
    · exact ⟨j,by omega,i,by omega,m+k,by omega,lt,by omega,hk⟩
    · exact ⟨i,by omega,j,by omega,m+k,by omega,gt,by omega,hk⟩
  push Not at other
  have same (j : ℕ) (hj : T+1 ≤ j) : digit b n z j ≡ x [MOD s] := by
    by_cases e : digit b n z j = x
    · rw [e]
    · rw [other j hj e,show b-1=x+s by dsimp [s,x]; omega]
      exact Nat.add_modEq_right
  obtain ⟨j,hj⟩ := hit_of_periodic_mod (n:=n) (z:=z) (T:=T+1)
    (by omega : 1 < b) hs (show 0 < 1 by omega) (fun j h =>
      (same (j+1) (by omega)).trans (same j h).symm)
  have := alive j
  omega

#print axioms max_in_block
#print axioms recurrent_small
#print axioms three_digits

#print axioms power_carry
#print axioms scaled_word
#print axioms hit_of_periodic_mod

end RumorPeriod

