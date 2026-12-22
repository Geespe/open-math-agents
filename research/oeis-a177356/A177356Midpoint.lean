import OMAStatements.S_oeis_a177356

/-! OEIS A177356, partial results for the running modulus recurrence.
Source: https://oeis.org/A177356 (the conjecture in Comments).
The code, weight and unrolling identity follow A177356ModularPeriod.lean.
Here a = b-1.
The digits are indexed by the elapsed time at which the step starts. -/
namespace RumorMid
open OMA.S_oeis_a177356 (rumorSeq)

def digit (b n z i : ℕ) : ℕ :=
  b * rumorSeq b n z i / (i+1+n)

def word (b : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b * word b d i t + d (i+t)

def weight (b : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b * weight b d i t + (t+1) * d (i+t)

variable {b a n z i t : ℕ}

private theorem step (b n z i : ℕ) :
    rumorSeq b n z (i+1) + (i+1+n) * digit b n z i = b * rumorSeq b n z i := by
  rw [rumorSeq, digit, Nat.mod_add_div]

private theorem unroll (b n z i t : ℕ) :
    b^t * rumorSeq b n z i =
      (i+n)*word b (digit b n z) i t + weight b (digit b n z) i t +
        rumorSeq b n z (i+t) := by
  induction t with
  | zero => simp [word,weight]
  | succ t ih =>
    rw [pow_succ',mul_assoc,ih,word,weight,← Nat.add_assoc i t 1]
    have e := step b n z (i+t)
    nlinarith only [e]

private theorem bound (hi : 0 < i) : rumorSeq b n z i < i+n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [rumorSeq]
  exact Nat.mod_lt _ (by omega)

private theorem digit_bound (hb : b=a+1) (hi : 0 < i) : digit b n z i ≤ a := by
  have h := bound (b:=b) (n:=n) (z:=z) hi
  suffices digit b n z i < b by omega
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1+n)).mpr
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- A centered state on physical row m. -/
def center (a m x : ℕ) : ℤ := 2*(a:ℤ)*x - a*m - (a+1:ℤ)

/-- Signed contribution of the first t digits. -/
def drift (b a : ℕ) (d : ℕ → ℕ) (i t : ℕ) : ℤ :=
  2*(b:ℤ)*word b d i t + b*((b:ℤ)^t-1) - 4*(a:ℤ)*weight b d i t - 2*(a:ℤ)*t

private theorem drift_step (hb : b=a+1) (d : ℕ → ℕ) (i t : ℕ) :
    drift b a d i (t+1) = (b:ℤ)*drift b a d i t +
      (2*(a:ℤ)*(t+1)-b)*(a-2*(d (i+t):ℤ)) := by
  subst b
  simp only [drift, word, weight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
  ring

private theorem drift_bound (ha : 2 ≤ a) (hb : b=a+1) (hi : 0 < i)
    (n z t : ℕ) :
    let D := drift b a (digit b n z) i t
    let U := (b:ℤ)*((b:ℤ)^t-1) - 2*(a:ℤ)*t;
    (0-U ≤ D ∧ D ≤ U) := by
  induction t with
  | zero => simp [drift, word, weight]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [drift_step hb, pow_succ, Nat.cast_succ]
    have hd := digit_bound (n:=n) (z:=z) hb (by omega : 0 < i+t)
    have h : (0:ℤ) ≤ 2*(a:ℤ)*(t+1)-b := by
      nlinarith [show (2:ℤ) ≤ a by omega, show (b:ℤ)=a+1 by omega]
    have lo := mul_le_mul_of_nonneg_left
      (show -(a:ℤ) ≤ (a:ℤ)-2*digit b n z (i+t) by omega) h
    have up := mul_le_mul_of_nonneg_left
      (show (a:ℤ)-2*digit b n z (i+t) ≤ a by omega) h
    have le := mul_le_mul_of_nonneg_left ih.1 (Nat.cast_nonneg (α:=ℤ) b)
    have ge := mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α:=ℤ) b)
    have eq : (b:ℤ) = a+1 := by omega
    rw [eq] at lo up le ge ⊢
    constructor <;> linarith only [lo,up,le,ge]

private theorem centered_bound (ha : 2 ≤ a) {m x : ℕ} (hx : 0 < x) (hm : x < m) :
    -(a:ℤ)*m < center a m x ∧ center a m x < (a:ℤ)*m := by
  unfold center
  have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x by omega) (Nat.cast_nonneg (α:=ℤ) a)
  have k := mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ m by omega) (Nat.cast_nonneg (α:=ℤ) a)
  constructor <;> linarith

private theorem centered_ne (ha : 2 ≤ a) (m x : ℕ) : center a m x ≠ 0 := by
  intro h
  unfold center at h
  have e : (a:ℤ) * (2*(x:ℤ)-m-1) = 1 := by linarith
  have hdiv : (a:ℤ) ∣ 1 := ⟨_, e.symm⟩
  have hn := Int.le_of_dvd (by decide : (0:ℤ)<1) hdiv
  omega

/-- A positive endpoint fixes the whole length-t quotient word. -/
theorem alignment (ha : 2 ≤ a) (hb : b=a+1) (hi : 0 < i)
    (hm : 2*a*(i+n) + b = b*b^t) (hy : 0 < rumorSeq b n z (i+t)) :
    2*a*rumorSeq b n z i = b*(word b (digit b n z) i t+1) ∧
    2 * center a (i+t+n) (rumorSeq b n z (i+t)) = drift b a (digit b n z) i t := by
  have hd : b ∣ 2*a*rumorSeq b n z i := by
    have hm' : b ∣ 2*a*(i+n) := (Nat.dvd_add_left (dvd_refl b)).mp (hm ▸ dvd_mul_right b (b^t) : b ∣ 2*a*(i+n)+b)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have e := congrArg (fun x => 2*a*x) (step b n z j)
    rw [mul_add, ← mul_assoc _ _ (digit b n z j)] at e
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hm' (digit b n z j))).mp
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_mul_right b _) _
  obtain ⟨v,hv⟩ := hd
  have hc := centered_bound ha hy (bound (by omega : 0 < i+t))
  have hu := drift_bound ha hb hi n z t
  dsimp only at hu
  have hw := unroll b n z i t
  have E :
      2 * center a (i+t+n) (rumorSeq b n z (i+t)) - drift b a (digit b n z) i t =
      2*(b:ℤ)*(b:ℤ)^t*((v:ℤ)-word b (digit b n z) i t-1) := by
    have E1 : (b:ℤ)^t * rumorSeq b n z i =
        ((i:ℤ)+n)*word b (digit b n z) i t + weight b (digit b n z) i t +
        rumorSeq b n z (i+t) := by exact_mod_cast hw
    have E2 : 2*(a:ℤ)*((i:ℤ)+n)+b = (b:ℤ)*b^t := by exact_mod_cast hm
    have E3 : 2*(a:ℤ)*rumorSeq b n z i = (b:ℤ)*v := by exact_mod_cast hv
    have E4 : (b:ℤ) = a+1 := by omega
    unfold center drift
    push_cast
    linear_combination -4*(a:ℤ)*E1 - (2*(word b (digit b n z) i t:ℤ)+1)*E2 +
      2*(b:ℤ)^t*E3 + 2*E4
  have hM : 2*(a:ℤ)*((i:ℤ)+n)+b = (b:ℤ)*b^t := by exact_mod_cast hm
  push_cast at hc
  have pos : (0:ℤ) < b := by omega
  have hK : (0:ℤ) < 2*(b:ℤ)*(b:ℤ)^t := by positivity
  have eq : (v:ℤ)-word b (digit b n z) i t-1 = 0 := by
    apply le_antisymm
    · by_contra! h
      have le := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (v:ℤ)-word b (digit b n z) i t-1 by omega) hK.le
      linarith only [E, hc.1, hc.2, hu.1, hu.2, hM, le, pos]
    · by_contra! h
      have le := mul_le_mul_of_nonneg_left (show (v:ℤ)-word b (digit b n z) i t-1 ≤ -1 by omega) hK.le
      linarith only [E, hc.1, hc.2, hu.1, hu.2, hM, le, pos]
  rw [eq,mul_zero] at E
  exact ⟨hv.trans (congrArg (b * ·) (by omega)), sub_eq_zero.mp E⟩

private theorem center_step (hb : b=a+1) (n z j : ℕ) :
    center a (j+1+n) (rumorSeq b n z (j+1)) =
      (b:ℤ)*center a (j+n) (rumorSeq b n z j) +
      (a:ℤ)*(j+1+n)*(a-2*(digit b n z j:ℤ)) := by
  have h := step b n z j
  have e : (rumorSeq b n z (j+1):ℤ) + ((j:ℤ)+1+n)*digit b n z j =
      (b:ℤ)*rumorSeq b n z j := by exact_mod_cast h
  unfold center
  push_cast
  rw [show (b:ℤ)=a+1 by omega] at e ⊢
  linear_combination 2*(a:ℤ)*e

private theorem drift_scale {s : ℤ} {d : ℕ → ℕ} (ha : 2 ≤ a) (hb : b=a+1)
    {l : ℕ} (h : ∀ j < t, s*((a:ℤ)-2*d (i+(l+j))) ≤ 0) :
    s*drift b a d i (l+t) ≤ (b:ℤ)^t * (s*drift b a d i l) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, drift_step hb, pow_succ']
    have le := mul_le_mul_of_nonneg_left (ih (fun j hj => h j (by omega)))
      (Nat.cast_nonneg (α:=ℤ) b)
    have coef : (0:ℤ) ≤ 2*(a:ℤ)*((↑(l+t):ℤ)+1)-b := by
      nlinarith [show (2:ℤ) ≤ a by omega, show (b:ℤ)=a+1 by omega]
    have k := mul_nonpos_of_nonneg_of_nonpos coef (h t (by omega))
    linarith only [k, le]

private theorem center_scale {s : ℤ} (hb : b=a+1)
    (h : ∀ j < t, s*((a:ℤ)-2*digit b n z (i+j)) ≤ 0) :
    s*center a (i+t+n) (rumorSeq b n z (i+t)) ≤
      (b:ℤ)^t * (s*center a (i+n) (rumorSeq b n z i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, center_step hb, pow_succ']
    have le := mul_le_mul_of_nonneg_left (ih (fun j hj => h j (by omega)))
      (Nat.cast_nonneg (α:=ℤ) b)
    have k := mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℤ) ≤ (a:ℤ)*(↑(i+t)+1+n) by positivity) (h t (by omega))
    linarith only [k, le]

private theorem size (hb : 3 ≤ b) (ht : 2 ≤ t) : 4*t+1 ≤ b^t := by
  induction t, ht using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
    rw [pow_succ']
    nlinarith [Nat.mul_le_mul_right (b^k) hb]

private theorem sign_hit {s : ℤ} {r : ℕ} (ha : 2 ≤ a) (hb : b=a+1)
    (hi : 0 < i) (ht : 2 ≤ t) (hm : 2*a*(i+n)+b = b*b^t)
    (hr : r ≤ t+1) (hs : s=1 ∨ s= -1)
    (hy : 0 < rumorSeq b n z (i+t)) (hf : 0 < rumorSeq b n z (i+t+r))
    (hmode : r=t+1 ∨ (r=1 ∧ 4 ≤ b ∧ a%2=1)) :
    ∃ j < t+r, 0 < s*((a:ℤ)-2*digit b n z (i+j)) := by
  by_contra! h
  let d := digit b n z
  have hD := (alignment ha hb hi hm hy).2
  have hneg : s*drift b a d i t ≤ 0 := by
    have hd := drift_scale (t:=t) (s:=s) (d:=d) (i:=i) (l:=0) ha hb
      (fun j hj => by simpa [d] using h j (by omega))
    simpa [drift, word, weight] using hd
  have nh : s*center a (i+t+n) (rumorSeq b n z (i+t)) ≤ -1 := by
    have ne := centered_ne ha (i+t+n) (rumorSeq b n z (i+t))
    change s*drift b a (digit b n z) i t ≤ 0 at hneg
    rcases hs with hs|hs <;> rw [hs] at hneg ⊢ <;> omega
  have growth := center_scale (s:=s) (t:=r) (i:=i+t) (n:=n) (z:=z) hb
    (fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega))
  have cap : (a:ℤ)*(↑(i+t+r+n):ℤ) < (b:ℤ)*(b:ℤ)^t := by
    have tt := size (by omega : 3 ≤ b) ht
    have hh := Nat.mul_le_mul_left b (show 2*(t+r) ≤ b^t+1 by omega)
    have kk := Nat.mul_lt_mul_of_pos_right (show a<b by omega) (show 0 < 2*(t+r) by omega)
    have lim : a*(i+t+r+n) < b*b^t := by linarith only [hm,hh,kk]
    exact_mod_cast lim
  have last := centered_bound ha hf (bound (by omega : 0 < i+t+r))
  have low : -((b:ℤ)*(b:ℤ)^t) < s*center a (i+t+r+n) (rumorSeq b n z (i+t+r)) := by
    rcases hs with hs|hs <;> rw [hs] <;> linarith only [cap,last.1,last.2]
  rcases hmode with hmode | ⟨rfl,hb4,ho⟩
  · rw [hmode] at low growth
    rw [pow_succ'] at growth
    have k := mul_le_mul_of_nonneg_left nh (by positivity : (0:ℤ) ≤ (b:ℤ)*(b:ℤ)^t)
    linarith only [k,growth,low]
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have fst : s*((a:ℤ)-2*d i) ≤ -1 := by
      have e := h 0 (by omega)
      change s*((a:ℤ)-2*d i) ≤ 0 at e
      rcases hs with hs|hs <;> rw [hs] at e ⊢ <;> omega
    have hd := drift_scale (t:=u) (s:=s) (d:=d) (i:=i) (l:=1) ha hb
      (fun j hj => h (1+j) (by omega))
    rw [Nat.add_comm 1 u, drift_step hb d i 0] at hd
    have at0 : drift b a d i 0 = 0 := by simp [drift,word,weight]
    rw [at0] at hd
    simp only [Nat.cast_zero, zero_add, Nat.add_zero, mul_zero] at hd
    have coeff : (2:ℤ) ≤ 2*(a:ℤ)-b := by omega
    have kd := mul_le_mul_of_nonneg_left fst (by omega : (0:ℤ) ≤ 2*(a:ℤ)-b)
    have bd : s*drift b a d i (u+1) ≤ (b:ℤ)^u*(-2) := by
      apply hd.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [coeff,kd]
    change 2*center _ _ _ = drift b a d i (u+1) at hD
    rw [← hD] at bd
    have power : (2:ℤ) ≤ (b:ℤ)^u := by
      have hu : 1 ≤ u := by omega
      have e := Nat.pow_le_pow_right (by omega : 0 < b) hu
      rw [pow_one] at e
      exact_mod_cast (by omega : 2 ≤ b^u)
    have strong : s*center a (i+(u+1)+n) (rumorSeq b n z (i+(u+1))) ≤ -2 := by
      linarith only [bd,power]
    let j := i+(u+1)
    have he := h (u+1) (by omega)
    change s*((a:ℤ)-2*digit b n z j) ≤ 0 at he
    change s*center a (j+n) (rumorSeq b n z j) ≤ -2 at strong
    unfold center at strong
    have es := step b n z j
    have lim := bound (b:=b) (n:=n) (z:=z) (show 0 < j+1 by omega)
    rcases hs with hs|hs
    · rw [hs] at strong he
      have hx : j+1+n ≤ 2*rumorSeq b n z j := by
        apply le_of_mul_le_mul_left _ (by omega : 0 < b)
        have hq : b ≤ 2*digit b n z j := by omega
        nlinarith only [es, Nat.mul_le_mul_left (j+1+n) hq, Nat.zero_le (rumorSeq b n z (j+1))]
      have e := Nat.mul_le_mul_left a hx
      have ee := (Nat.cast_le (α:=ℤ)).mpr e
      push_cast at strong ee
      linarith only [strong,ee]

    · rw [hs] at strong he
      have hx : 2*rumorSeq b n z j ≤ j+1+n := by
        apply le_of_mul_le_mul_left _ (by omega : 0 < b)
        have hq : 2*(digit b n z j+1) ≤ b := by omega
        nlinarith only [es, lim, Nat.mul_le_mul_left (j+1+n) hq]
      have e := Nat.mul_le_mul_left a hx
      have ee := (Nat.cast_le (α:=ℤ)).mpr e
      push_cast at strong ee
      linarith only [strong,ee]

/-- Center crossing on a finite interval. The extra number of digits r
can be taken as t+1 for every base at least 3, or just 1 for even bases. -/
theorem crossing {r : ℕ} (ha : 2 ≤ a) (hb : b=a+1)
    (hi : 0 < i) (ht : 2 ≤ t) (hm : 2*a*(i+n)+b = b*b^t)
    (hy : 0 < rumorSeq b n z (i+t)) (hf : 0 < rumorSeq b n z (i+t+r))
    (hmode : r=t+1 ∨ (r=1 ∧ 4 ≤ b ∧ a%2=1)) :
    (∃ j < t+r, 2*digit b n z (i+j) < a) ∧
    (∃ j < t+r, a < 2*digit b n z (i+j)) := by
  have hr : r ≤ t+1 := by omega
  obtain ⟨j,hj,lj⟩ := sign_hit (s:=1) ha hb hi ht hm hr (Or.inl rfl) hy hf hmode
  obtain ⟨k,hk,lk⟩ := sign_hit (s:=-1) ha hb hi ht hm hr (Or.inr rfl) hy hf hmode
  exact ⟨⟨j,hj,by omega⟩,⟨k,hk,by omega⟩⟩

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
    have hd := digit_bound (n:=n) (z:=z) eq (by omega : 0 < i+t)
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

/-- A divisibility condition for a family of intervals without first zeros. -/
private theorem incoming_multiple {q c : ℕ} (hi : 0 < i)
    (hm : b^(t+1) ∣ q*(i+n)+b*c) : b ∣ q*rumorSeq b n z i := by
  have dv : b ∣ q*(i+n)+b*c :=
    dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) hm
  have hm' := (Nat.dvd_add_left (dvd_mul_right b c)).mp dv
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have e := congrArg (fun x => q*x) (step b n z j)
  rw [mul_add, ← mul_assoc _ _ (digit b n z j)] at e
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hm' (digit b n z j))).mp
  rw [e]
  exact dvd_mul_of_dvd_right (dvd_mul_right b _) _

private theorem gap_arith {q c A G X Y B M s v : ℕ}
    (ha : 0 < a) (hb : b=a+1)
    (hlo : b*c < q) (hhi : q ≤ (c+1)*a)
    (hm : q*M+b*c=b*B*s) (hv : q*X=b*v)
    (hX : 0 < X) (hB : 0 < B)
    (hA : A < B) (hG : A ≤ G) (hW : a*(G+t)+1 ≤ B+a*A)
    (he : B*X=M*A+G+Y) :
    t < Y ∧
    a*q*t + a*b + b*((c+1)*a-q)*(B-1) ≤ a*q*Y := by
  have pos : 0 < G+Y := by
    by_contra! hh
    have az : A=0 := by omega
    have vz : 0 < B*X := Nat.mul_pos hB hX
    rw [az,mul_zero] at he
    omega
  have strict : b*c*A < q*(G+Y) := by
    have p := Nat.mul_lt_mul_of_pos_right hlo pos
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show A ≤ G+Y by omega)) p
  have eq : b*B*v+b*c*A=b*B*(s*A)+q*(G+Y) := by
    have e := congrArg (fun x => q*x) he
    have f := congrArg (fun x => x*A) hm
    have g := congrArg (fun x => B*x) hv
    nlinarith only [e,f,g]
  have lt : s*A < v := by
    by_contra! h
    have := Nat.mul_le_mul_left (b*B) h
    omega
  have bottom : b*B + b*c*A ≤ q*(G+Y) := by
    have := Nat.mul_le_mul_left (b*B) lt
    rw [Nat.mul_succ] at this
    omega
  have top : a*q*(G+t) ≤ a*(b*c)*A+(q*b-a*(b*c))*(B-1) := by
    have h1 := Nat.mul_le_mul_left q hW
    have h2 := Nat.mul_le_mul_left (a*(q-b*c)) (show A+1 ≤ B by omega)
    have hv' : a*(b*c) ≤ q*b := by
      exact Nat.mul_le_mul (by omega : a ≤ b) hlo.le |>.trans (by rw [mul_comm b q])
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hlo.le
    have ha1 : q-b*c=u := by omega
    have ha2 : q*b-a*(b*c)+a*(b*c)=q*b := Nat.sub_add_cancel hv'
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ B by omega)
    have ha3 : B-1=w := by omega
    rw [ha3]
    rw [ha1] at h2
    have h3 := congrArg (fun x => x*w) ha2
    generalize q*b-a*(b*c) = D at h3 ⊢
    rw [hw] at h1 h2
    rw [hu] at h1 h3 ⊢
    rw [hb] at h1 h3 ⊢
    nlinarith only [h1,h2,h3]
  have target : a*q*t + a*b + b*((c+1)*a-q)*(B-1) ≤ a*q*Y := by
    have bot := Nat.mul_le_mul_left a bottom
    have eq1 : q*b-a*(b*c)+b*((c+1)*a-q)=a*b := by
      have ne : a*(b*c) ≤ q*b := by
        calc
          _ ≤ b*q := Nat.mul_le_mul (by omega) hlo.le
          _ = _ := mul_comm _ _
      have e := Nat.sub_add_cancel ne
      have g := congrArg (fun x => b*x) (Nat.sub_add_cancel hhi)
      nlinarith only [e,g]
    have e := congrArg (fun x => x*(B-1)) eq1
    have f := congrArg (fun x => a*b*x) (Nat.sub_add_cancel (show 1 ≤ B by omega))
    nlinarith only [bot,top,e,f]
  refine ⟨?_,target⟩
  by_contra! bad
  have := Nat.mul_le_mul_left (a*q) bad
  have hp : 0 < a*b := Nat.mul_pos ha (by omega)
  omega

/-- On entering a row M>n with positive state, a divisibility condition
rules out a first zero for the next t steps and gives a quantitative
lower bound for the endpoint. Here M=i+n and b=a+1. -/
theorem protected_interval {q c : ℕ} (ha : 0 < a) (hb : b=a+1)
    (hi : 0 < i) (hx : 0 < rumorSeq b n z i)
    (hlo : b*c < q) (hhi : q ≤ (c+1)*a)
    (hm : b^(t+1) ∣ q*(i+n)+b*c) :
    t < rumorSeq b n z (i+t) ∧
    a*q*t + a*b + b*((c+1)*a-q)*(b^t-1) ≤ a*q*rumorSeq b n z (i+t) := by
  obtain ⟨v,hv⟩ := incoming_multiple (z:=z) hi hm
  obtain ⟨s,hs⟩ := hm
  rw [pow_succ'] at hs
  obtain ⟨hA,hG,hW⟩ := limits (by omega : 1 < b) hi t n z
  rw [show b-1=a by omega] at hW
  exact gap_arith ha hb hlo hhi hs hv hx (pow_pos (by omega) t) hA hG hW (unroll b n z i t)

/-- At the midpoint row, positive entry guarantees that both the
alignment identity and the protected interval apply for all b ≥ 3. -/
theorem midpoint_window (ha : 2 ≤ a) (hb : b = a+1) (hi : 0 < i)
    (hx : 0 < rumorSeq b n z i) (hm : 2*a*(i+n)+b = b*b^t) :
    t < rumorSeq b n z (i+t) ∧
    2*a*rumorSeq b n z i = b*(word b (digit b n z) i t+1) := by
  have dv : b^(t+1) ∣ 2*a*(i+n)+b*1 := by
    rw [mul_one, hm, pow_succ']
  have h := (protected_interval (by omega : 0 < a) hb hi hx
    (by omega : b*1 < 2*a) (by omega) dv).1
  exact ⟨h,(alignment ha hb hi hm (by omega : 0 < rumorSeq b n z (i+t))).1⟩

private theorem rows (hb : b=a+1) (ha : 2 ≤ a) (k : ℕ) :
    ∃ m : ℕ, k ≤ m ∧ 2*a*m+b = b*b^(2*k) := by
  obtain ⟨c,hc⟩ : ∃ c : ℕ, 2*c=b*(b+1) := by
    rcases Nat.even_or_odd b with ⟨u,hu⟩|⟨u,hu⟩
    · exact ⟨u*(b+1), by rw [hu]; ring⟩
    · exact ⟨b*(u+1), by rw [hu]; ring⟩
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨m,hm,e⟩ := ih
    refine ⟨b^2*m+c,?_,?_⟩
    · have hl : 1 ≤ b^2 := by nlinarith
      have h := Nat.mul_le_mul_right m hl
      have pos : 0 < c := by nlinarith
      omega
    · rw [Nat.mul_succ, pow_add]
      have f := congrArg (fun x => b^2*x) e
      have g := congrArg (fun x => a*x) hc
      rw [hb] at f g ⊢
      nlinarith only [f,g]

/-- Every tail of a positive trajectory has digits strictly below and
strictly above the midpoint. This rules out one-sided tails in any base ≥ 3. -/
theorem every_tail (hb : 3 ≤ b) (alive : ∀ j, 0 < rumorSeq b n z j) (T : ℕ) :
    (∃ j ≥ T, 2*digit b n z j < b-1) ∧ (∃ j ≥ T, b-1 < 2*digit b n z j) := by
  obtain ⟨m,hm,he⟩ := rows (by omega : b=b-1+1) (by omega) (T+n+1)
  let i := m-n
  let t := 2*(T+n+1)
  have hi : 0 < i ∧ T ≤ i ∧ i+n=m := by dsimp [i]; omega
  rw [← hi.2.2] at he
  obtain ⟨⟨j,_,hj⟩,⟨k,_,hk⟩⟩ := crossing (by omega) (by omega : b=b-1+1)
    hi.1 (show 2 ≤ t by dsimp [t]; omega) he (alive _) (alive _) (Or.inl rfl)
  exact ⟨⟨i+j,by omega,hj⟩,⟨i+k,by omega,hk⟩⟩

end RumorMid

#print axioms RumorMid.protected_interval
#print axioms RumorMid.midpoint_window
#print axioms RumorMid.alignment
#print axioms RumorMid.crossing
#print axioms RumorMid.every_tail


