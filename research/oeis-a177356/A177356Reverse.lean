import OMAStatements.S_oeis_a177356

/-! Inverse images of zero at rows divisible by a power of the base.
The physical modulus at elapsed time i is n+i. -/
namespace RumorReverse
open OMA.S_oeis_a177356 (rumorSeq)

variable {b r t v A n x Q : ℕ}

/-- A reverse word of t digits. The units digit r enters the final row.
The auxiliary value is the position-weighted word divided by b^t. -/
inductive Code (b r : ℕ) : ℕ → ℕ → ℕ → Prop where
  | one (hr : r < b) : Code b r 1 0 r
  | step {t v A d w : ℕ} (prev : Code b r t v A) (hd : d < b)
      (hw : b*w = v+t*d) : Code b r (t+1) w (A+b^t*d)

theorem Code.bounds (hb : 1 < b) (h : Code b r t v A) :
    0 < t ∧ v < t ∧ (2 ≤ t → v+1 < t) ∧ A < b^t ∧ r < b := by
  induction h with
  | one hr => simp [hr]
  | @step t v A d w prev hd hw ih =>
    obtain ⟨ht,hv,_,hA,hr⟩ := ih
    have hw' : w < t := by
      apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ b)
      nlinarith only [hw, hv, Nat.mul_le_mul_left t hd]
    have hC : A+b^t*d < b^(t+1) := by
      rw [pow_succ]
      nlinarith only [hA, Nat.mul_le_mul_left (b^t) hd]
    exact ⟨by omega, by omega, by omega, hC, hr⟩

private theorem shift (b n x i : ℕ) :
    rumorSeq b n x (i+1) = rumorSeq b (n+1) ((b*x)%(n+1)) i := by
  induction i with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ i ih =>
    rw [rumorSeq, ih]
    conv => rhs; rw [rumorSeq]
    congr 1
    omega

private theorem extend_eq {y d w : ℕ}
    (hn : n+(t+1) = b^(t+1)*Q) (hy : y+v = b*Q*A)
    (hw : b*w = v+t*d) :
    b*(Q*(A+b^t*d)) = y + (n+1)*d + b*w := by
  rw [pow_succ] at hn
  nlinarith only [congrArg (fun u : ℕ => u*d) hn, hy, hw]

private theorem buffer {y d : ℕ} (hb : 1 < b) (ht : 0 < t)
    (hn : n+(t+1) = b^(t+1)*Q)
    (hstep : b*x = y+(n+1)*d) (hd : d < b)
    (hy : y+b*Q ≤ n+2) (hy' : 2 ≤ t → y+3*(b*Q) ≤ n+1+2)
    (hd0 : t = 1 → d = 0) : x+3*Q ≤ n+2 := by
  by_cases ht1 : t = 1
  · rw [hd0 ht1, mul_zero, add_zero] at hstep
    rw [ht1, show 1+1 = 2 by rfl, pow_two] at hn
    have h1 : 2*Q ≤ b*Q := Nat.mul_le_mul_right Q hb
    have h2 : 2*(b*Q) ≤ b*b*Q := by
      rw [mul_assoc b b Q]
      exact Nat.mul_le_mul_right (b*Q) hb
    nlinarith only [hstep, hy, hn, h1, h2, Nat.mul_le_mul_right x hb]
  · have h3 := hy' (by omega)
    apply le_of_mul_le_mul_left _ (by omega : 0 < b)
    nlinarith only [hstep, h3, hb, Nat.mul_le_mul_left (n+1) hd]

/-- Every formal code gives an actual orbit, with a margin from the upper
boundary for length at least two. -/
theorem Code.realize (hb : 1 < b) (h : Code b r t v A) (hQ : 0 < Q)
    (hn : n+t = b^t*Q) :
    ∃ x, x+v = Q*A ∧ x+Q ≤ n+1 ∧ (2 ≤ t → x+3*Q ≤ n+2) ∧
      rumorSeq b n x t = 0 ∧ rumorSeq b n x (t-1) = b^(t-1)*Q*r := by
  induction h generalizing n Q with
  | one hr =>
    rw [pow_one] at hn
    refine ⟨Q*r, by simp, ?_, by omega, ?_, by simp [rumorSeq]⟩
    · nlinarith only [hn, Nat.mul_le_mul_left Q hr]
    · have he : b*(Q*r) = (1+n)*r := by
        rw [← mul_assoc, ← hn, Nat.add_comm n 1]
      simp only [rumorSeq, he, Nat.mul_mod_right]
  | @step t v A d w prev hd hw ih =>
    obtain ⟨ht, hv, _, _, _⟩ := prev.bounds hb
    have hn' : n+1+t = b^t*(b*Q) := by rw [pow_succ, mul_assoc] at hn; omega
    obtain ⟨y,hy,hyb,hyb',hz,hr⟩ := ih (n := n+1) (Q := b*Q) (by positivity) hn'
    have he := extend_eq hn hy hw
    have hle : w ≤ Q*(A+b^t*d) :=
      le_of_mul_le_mul_left (by omega : b*w ≤ b*(Q*(A+b^t*d))) (by omega)
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hle
    have hx' : x+w = Q*(A+b^t*d) := by omega
    rw [← hx', mul_add] at he
    have hstep : b*x = y+(n+1)*d := by omega
    have hd0 : t = 1 → d = 0 := by
      intro ht1
      rw [ht1, one_mul, show v = 0 by omega, zero_add] at hw
      by_cases hw0 : w = 0
      · simp [hw0] at hw; omega
      · nlinarith [Nat.mul_le_mul_left b (show 1 ≤ w by omega)]
    have hbound := buffer hb ht hn hstep hd hyb hyb' hd0
    have hylt : y < n+1 := by nlinarith [Nat.mul_le_mul_left b hQ]
    have hmod : b*x % (n+1) = y := by
      rw [hstep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hylt]
    refine ⟨x, hx', by omega, fun _ => hbound, ?_, ?_⟩
    · rw [shift, hmod, hz]
    · rw [Nat.add_sub_cancel, show t = t-1+1 by omega, shift, hmod, hr]
      have hp : b^(t-1+1) = b^(t-1)*b := pow_succ _ _
      rw [hp, mul_assoc (b^(t-1)) b Q]

/-- Extract the reverse code from an actual hit. -/
theorem extract (hb : 1 < b) (ht : 0 < t) (hx : x ≤ n) (hn : n+t = b^t*Q)
    (hz : rumorSeq b n x t = 0) :
    ∃ r v A, Code b r t v A ∧ x+v = Q*A := by
  induction t using Nat.strong_induction_on generalizing n x Q with
  | h t ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    let d := b*x / (n+1)
    let y := b*x % (n+1)
    have hd : d < b := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hy : y < n+1 := Nat.mod_lt _ (by omega)
    have he : b*x = y + (n+1)*d := (Nat.mod_add_div _ _).symm
    rw [shift] at hz
    change rumorSeq b (n+1) y t = 0 at hz
    by_cases ht0 : t = 0
    · subst t
      rw [rumorSeq] at hz
      rw [pow_one] at hn
      refine ⟨d, 0, d, .one hd, ?_⟩
      rw [hz, zero_add, hn, mul_assoc] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by simpa using he)
    have hn' : n+1+t = b^t*(b*Q) := by rw [pow_succ, mul_assoc] at hn; omega
    obtain ⟨r,v,A,hcode,hA⟩ := ih t (by omega) (by omega) hy.le hn' hz
    have he' : b*(Q*(A+b^t*d)) = b*x+(v+t*d) := by
      rw [pow_succ] at hn
      nlinarith only [congrArg (fun u : ℕ => u*d) hn, he, hA]
    have hle : x ≤ Q*(A+b^t*d) :=
      le_of_mul_le_mul_left (by omega : b*x ≤ b*(Q*(A+b^t*d))) (by omega)
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hle
    rw [hw, mul_add] at he'
    exact ⟨r,w,_,.step hcode hd (by omega), hw.symm⟩


/-- Classification including the first-hit condition. The parameter r is
nonzero exactly when the state before the final step is nonzero. -/
theorem hit_iff (hb : 1 < b) (ht : 0 < t) (hQ : 0 < Q) (hn : n+t = b^t*Q) :
    x ≤ n ∧ rumorSeq b n x t = 0 ↔
      ∃ r v A, Code b r t v A ∧ x+v = Q*A := by
  constructor
  · exact fun ⟨hx,hz⟩ => extract hb ht hx hn hz
  · rintro ⟨r,v,A,h,hx⟩
    obtain ⟨y,hy,hyb,_,hz,_⟩ := h.realize hb hQ hn
    have : x = y := by omega
    exact ⟨by omega, this.symm ▸ hz⟩

theorem first_iff (hb : 1 < b) (ht : 0 < t) (hQ : 0 < Q) (hn : n+t = b^t*Q) :
    x ≤ n ∧ rumorSeq b n x t = 0 ∧ rumorSeq b n x (t-1) ≠ 0 ↔
      ∃ r v A, Code b r t v A ∧ x+v = Q*A ∧ 0 < r := by
  constructor
  · rintro ⟨hx,hz,hpos⟩
    obtain ⟨r,v,A,h,he⟩ := extract hb ht hx hn hz
    obtain ⟨y,hy,_,_,_,hr⟩ := h.realize hb hQ hn
    have : y = x := by omega
    subst y
    refine ⟨r,v,A,h,he,?_⟩
    by_contra! h0
    rw [hr, show r = 0 by omega, mul_zero] at hpos
    contradiction
  · rintro ⟨r,v,A,h,hx,hr⟩
    obtain ⟨y,hy,hyb,_,hz,hend⟩ := h.realize hb hQ hn
    have : y = x := by omega
    subst y
    refine ⟨by omega,hz,?_⟩
    rw [hend]
    exact (by positivity : 0 < b^(t-1)*Q*r).ne'

/-- With final digit fixed, v determines the entire code. -/
theorem Code.unique (hb : 1 < b) (h : Code b r t v A) {C : ℕ}
    (g : Code b r t v C) : A = C := by
  induction h generalizing C with
  | one hr =>
    cases g with
    | one => rfl
    | step prev _ _ => have := (prev.bounds hb).1; omega
  | @step t v A d w prev hd hw ih =>
    obtain ⟨ht,hv,_⟩ := prev.bounds hb
    cases g with
    | one => omega
    | @step _ u D e _ p he hg =>
      have hu := (p.bounds hb).2.1
      have de : d = e := by
        rcases lt_trichotomy d e with hlt | hde | hgt
        · nlinarith only [hv, hw, hg, Nat.mul_le_mul_left t hlt, Nat.zero_le u]
        · exact hde
        · nlinarith only [hu, hw, hg, Nat.mul_le_mul_left t hgt, Nat.zero_le v]
      subst e
      have : u = v := by omega
      subst u
      rw [ih p]

/-- The units digit can be chosen freely. -/
theorem Code.free (h : Code b r t v A) {s : ℕ} (hs : s < b) :
    ∃ D, A = D+r ∧ Code b s t v (D+s) := by
  induction h with
  | one => exact ⟨0,by simp,by simpa using Code.one hs⟩
  | @step t v A d w prev hd hw ih =>
    obtain ⟨D,he,hD⟩ := ih
    exact ⟨D+b^t*d,by omega,by rw [add_right_comm]; exact .step hD hd hw⟩

/-- The remaining weight is the sum of the proper low-order subwords. -/
theorem Code.defect (hb : 1 < b) (h : Code b r t v A) :
    ∃ D, (t-1)*A = b^t*v + D ∧ D+t+1 ≤ b^t := by
  induction h with
  | one hr => exact ⟨0,by simp,by rw [pow_one]; omega⟩
  | @step t v A d w prev hd hw ih =>
    obtain ⟨D,he,hD⟩ := ih
    obtain ⟨ht,_,_,hA,_⟩ := prev.bounds hb
    have htA : t*A = (t-1)*A + A := by
      rw [← add_one_mul, show t-1+1 = t by omega]
    refine ⟨D+A,?_,?_⟩
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc (b^t) b, hw]
      nlinarith only [htA,he]
    · rw [pow_succ]
      nlinarith only [hD,hA,Nat.mul_le_mul_left (b^t) hb]

/-- There are no coincidences between seeds assigned to different words. -/
theorem Code.read (hb : 1 < b) (h : Code b r t v A) (hQ : 0 < Q)
    (hn : n+t = b^t*Q) (hx : x+v = Q*A) : b^t*x / (n+1) = A := by
  obtain ⟨D,he,hD⟩ := h.defect hb
  have ht := (h.bounds hb).1
  have htA : t*A = (t-1)*A + A := by
    rw [← add_one_mul, show t-1+1 = t by omega]
  have hlt : D < n+1 := by nlinarith only [hn,hD,Nat.mul_le_mul_left (b^t) hQ]
  have hmain : b^t*x = D + (n+1)*A := by
    nlinarith only [congrArg (fun u : ℕ => u*A) hn, he, htA,
      congrArg (fun u : ℕ => b^t*u) hx]
  rw [hmain, Nat.add_mul_div_left _ _ (by omega : 0 < n+1), Nat.div_eq_of_lt hlt, zero_add]

theorem Code.zero (hb : 1 < b) (ht : 0 < t) (hr : r < b) : Code b r t 0 r := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; exact .one hr
    · simpa using Code.step (d := 0) (w := 0) (ih (by omega)) (by omega) (by simp)

/-- Pad the low end by J digits, of which only the units digit
can be nonzero. Every old word lifts if b^t divides J. -/
theorem Code.lift (hb : 1 < b) (h : Code b r t v A) {s J R : ℕ}
    (hs : s < b) (hJ : 0 < J) (he : J = b^t*R) :
    Code b s (J+t) (R*A+v) (s+b^J*A) := by
  induction h generalizing R with
  | one hr =>
    rw [pow_one] at he
    exact .step (Code.zero hb hJ hs) hr (by rw [he]; ring)
  | @step t v A d w prev hd hw ih =>
    have he' : J = b^t*(b*R) := by rw [pow_succ, mul_assoc] at he; exact he
    have hprev := ih (R := b*R) he'
    have hh : b*(R*(A+b^t*d)+w) = b*R*A+v+(J+t)*d := by
      rw [he']
      nlinarith only [hw]
    rw [← Nat.add_assoc J t, mul_add (b^J), ← mul_assoc (b^J) (b^t),
        ← pow_add, ← add_assoc s]
    exact .step hprev hd hh

/-- The admissible auxiliary values with the free units digit set to zero. -/
def Valid (b t v : ℕ) : Prop := ∃ A, Code b 0 t v A

/-- The auxiliary value can be tested by decreasing remainders alone. -/
theorem valid_succ (hb : 1 < b) (ht : 0 < t) :
    Valid b (t+1) v ↔ v < t ∧ Valid b t (b*v % t) := by
  constructor
  · rintro ⟨C,h⟩
    have hlt := (h.bounds hb).2.2.1 (by omega)
    refine ⟨by omega,?_⟩
    cases h with
    | one => omega
    | @step _ u A d _ prev hd hw =>
      rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (prev.bounds hb).2.1]
      exact ⟨A,prev⟩
  · rintro ⟨hv,A,h⟩
    have hd : b*v / t < b :=
      (Nat.div_lt_iff_lt_mul ht).mpr (Nat.mul_lt_mul_of_pos_left hv (by omega))
    exact ⟨_,.step h hd (Nat.mod_add_div _ _).symm⟩

theorem Code.units (hb : 1 < b) (h : Code b r t v A) : A % b = r := by
  induction h with
  | one hr => exact Nat.mod_eq_of_lt hr
  | @step t v A d w prev hd hw ih =>
    have ht := (prev.bounds hb).1
    have hp : b^t = b * b^(t-1) := by rw [← pow_succ', show t-1+1 = t by omega]
    rw [hp, mul_assoc, Nat.add_mul_mod_self_left, ih]

/-- A parameter for one entire block of b seeds. -/
abbrev Vals (b t : ℕ) := {u : Fin t // Valid b t u.val}

private theorem allWords (u : Vals b t) (i : Fin b) :
    ∃ A, Code b i.val t u.val.val A := by
  obtain ⟨A,hA⟩ := u.property
  obtain ⟨D,_,hD⟩ := hA.free i.isLt
  exact ⟨_,hD⟩

/-- Counts multiply by at least b along the subsequence t ↦ b^t+t. -/
theorem grow (hb : 1 < b) :
    ∃ f : Vals b t × Fin b → Vals b (b^t+t), Function.Injective f := by
  have make (p : Vals b t × Fin b) :
      ∃ u : Vals b (b^t+t), ∃ A, Code b p.2.val t p.1.val.val A ∧
        Code b 0 (b^t+t) u.val.val (b^(b^t)*A) ∧ u.val.val = A+p.1.val.val := by
    obtain ⟨A,h⟩ := allWords p.1 p.2
    have h' := h.lift hb (s := 0) (J := b^t) (R := 1) (by omega)
      (by positivity) (by simp)
    rw [one_mul,zero_add] at h'
    exact ⟨⟨⟨_,(h'.bounds hb).2.1⟩,_,h'⟩,A,h,h',rfl⟩
  choose f hf using make
  refine ⟨f,?_⟩
  intro p q he
  obtain ⟨A,hA,hA',ha⟩ := hf p
  obtain ⟨C,hC,hC',hc⟩ := hf q
  rw [he] at hA' ha
  have : A = C := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b^(b^t)) (hA'.unique hb hC')
  subst C
  exact Prod.ext (Subtype.ext (Fin.ext (by omega)))
    (Fin.ext ((hA.units hb).symm.trans (hC.units hb)))

/-- Exactly b seeds per admissible auxiliary value, and the units digit
decides which ones have their first zero at the target row. -/
theorem blocks (hb : 1 < b) (ht : 2 ≤ t) (hQ : 0 < Q) (hn : n+t = b^t*Q) :
    ∃ f : Vals b t × Fin b → ℕ, Function.Injective f ∧
      (∀ x, x < n ∧ rumorSeq b n x t = 0 ↔ ∃ p, f p = x) ∧
      (∀ p, rumorSeq b n (f p) (t-1) = b^(t-1)*Q*p.2.val) ∧
      (∀ u i, f (u,i) = f (u,⟨0,by omega⟩) + Q*i.val) := by
  have make (p : Vals b t × Fin b) :
      ∃ x A, Code b p.2.val t p.1.val.val A ∧ x+p.1.val.val = Q*A ∧
        x < n ∧ rumorSeq b n x t = 0 ∧ rumorSeq b n x (t-1) = b^(t-1)*Q*p.2.val := by
    obtain ⟨A,h⟩ := allWords p.1 p.2
    obtain ⟨x,he,_,hx,hz,hr⟩ := h.realize hb hQ hn
    exact ⟨x,A,h,he,by have := hx ht; omega,hz,hr⟩
  choose f A h using make
  refine ⟨f,?_,?_,fun p => (h p).2.2.2.2,?_⟩
  · intro p q he
    obtain ⟨h1,h2,_⟩ := h p
    obtain ⟨g1,g2,_⟩ := h q
    rw [he] at h2
    have ha := (h1.read hb hQ hn h2).symm.trans (g1.read hb hQ hn g2)
    rw [ha] at h2
    exact Prod.ext (Subtype.ext (Fin.ext (by omega)))
      (Fin.ext (by rw [← h1.units hb, ← g1.units hb, ha]))
  · intro x
    constructor
    · rintro ⟨hx,hz⟩
      obtain ⟨r,v,C,hc,he⟩ := extract hb (by omega) hx.le hn hz
      obtain ⟨_,hv,_,_,hr⟩ := hc.bounds hb
      obtain ⟨D,_,hD⟩ := hc.free (s := 0) (by omega)
      let p : Vals b t × Fin b := (⟨⟨v,hv⟩,_,hD⟩,⟨r,hr⟩)
      obtain ⟨h1,h2,_⟩ := h p
      rw [h1.unique hb hc] at h2
      change f p + v = Q*C at h2
      exact ⟨p,by omega⟩
    · rintro ⟨p,rfl⟩
      exact ⟨(h p).2.2.1,(h p).2.2.2.1⟩
  · intro u i
    let z : Fin b := ⟨0,by omega⟩
    obtain ⟨h1,h2,_⟩ := h (u,i)
    obtain ⟨g1,g2,_⟩ := h (u,z)
    obtain ⟨D,he,hD⟩ := h1.free (s := 0) (by omega)
    rw [he, mul_add] at h2
    rw [g1.unique hb hD, add_zero] at g2
    change f (u,i) = f (u,z)+Q*i.val
    change f (u,i)+u.val.val = Q*D+Q*i.val at h2
    change f (u,z)+u.val.val = Q*D at g2
    omega

end RumorReverse

