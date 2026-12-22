import OMAStatements.S_oeis_a177356

/-! At suitably divisible moduli, one quotient digit can be cleared and
earlier digits can be set to make the new seed divisible by a power of the base. -/

namespace A177356TwoSwitches

open OMA.S_oeis_a177356 (rumorSeq)

private def replaceState (b r : ℤ) (z d : ℕ → ℤ) (h : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  if k ≤ h then z k + (v - d h) * b^k * r else z k

private def replaceDigit (d : ℕ → ℤ) (h : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  if k = h then v else d k

private theorem replace_step (b n r : ℤ) (z d : ℕ → ℤ) (h : ℕ) (v : ℤ)
    (factor : n + h + 1 = b^(h+1) * r)
    (step : ∀ k, b*z k = z (k+1) + d k * (n+k+1)) (k : ℕ) :
    b * replaceState b r z d h v k =
      replaceState b r z d h v (k+1) + replaceDigit d h v k * (n+k+1) := by
  rcases lt_trichotomy k h with before | rfl | after
  · simp only [replaceState, replaceDigit, if_pos before.le,
      if_pos (Nat.succ_le_of_lt before), if_neg before.ne, pow_succ]
    linear_combination step k
  · simp only [replaceState, replaceDigit, if_pos le_rfl, if_true,
      if_neg (show ¬ k+1 ≤ k by omega)]
    rw [pow_succ] at factor
    linear_combination step k - (v-d k)*factor
  · simpa only [replaceState, replaceDigit, if_neg (not_le_of_gt after),
      if_neg (show ¬ k+1 ≤ h by omega), if_neg after.ne'] using step k

private theorem select_digit (b r x d : ℤ) (hb : 1 < b) (cop : IsCoprime r b) :
    ∃ c : ℤ, 0 ≤ c ∧ c < b ∧ b ∣ x+(c-d)*r := by
  obtain ⟨u,v,bezout⟩ := cop
  let t := d-u*x
  refine ⟨t%b, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    v*x-(t/b)*r, ?_⟩
  have divmod : t%b+b*(t/b)=d-u*x := Int.emod_add_mul_ediv t b
  linear_combination r*divmod - x*bezout

private theorem bounds_of_clear_digit (b n : ℤ) (z d : ℕ → ℤ) (T : ℕ)
    (hb : 1 < b) (hn : 0 < n) (hT : 0 < T) (wide : 2*b^T ≤ n+T)
    (digits : ∀ k < T, 0 ≤ d k ∧ d k < b)
    (step : ∀ k < T, b*z k = z (k+1) + d k*(n+k+1))
    (clear : d (T-1) = 0) (finish : 0 ≤ z T ∧ z T < n+T) :
    ∀ k ≤ T, 0 ≤ z k ∧ z k < n+k := by
  let gap (k : ℕ) : ℤ := n+k-z k
  have hgap (k : ℕ) (hk : k < T) :
      b*(gap k+2) = gap (k+1)+2+(b-1-d k)*(n+k+1)+(b-2) := by
    dsimp [gap]
    linear_combination - step k hk
  have lift (k : ℕ) (hk : k < T) (nonneg : 0 ≤ z (k+1)) :
      0 ≤ z k ∧ gap (k+1)+2 ≤ b*(gap k+2) := by
    have hmod : 0 ≤ n+k+1 := by positivity
    have hd := digits k hk
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < b by omega)
      rw [step k hk]
      exact add_nonneg nonneg (mul_nonneg hd.1 hmod)
    · rw [hgap k hk]
      have := mul_nonneg (show 0 ≤ b-1-d k by omega) hmod
      omega
  have backward (s : ℕ) : ∀ hs : s ≤ T, 0 ≤ z (T-s) ∧
      (0 < s → n+T < b^s*(gap (T-s)+2)) := by
    induction s with
    | zero => exact fun _ => ⟨by simpa using finish.1, by omega⟩
    | succ s ih =>
      intro hs
      have hs' : s ≤ T := by omega
      have hk : T-(s+1) < T := by omega
      have next : T-(s+1)+1 = T-s := by omega
      have h := lift _ hk (by rw [next]; exact (ih hs').1)
      refine ⟨h.1, fun _ => ?_⟩
      cases s with
      | zero =>
        have e := hgap (T-1) (by omega)
        rw [clear, sub_zero, show T-1+1=T by omega] at e
        have large : n+T ≤ (b-1)*(n+T) := by
          nlinarith [mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ n+T by positivity)]
        have pos : 0 < gap T := by dsimp [gap]; omega
        norm_num [pow_one]
        rw [show n + ((T-1 : ℕ) : ℤ) + 1 = n+T by omega] at e
        simpa using (show n+T < b*(gap (T-1)+2) by omega)
      | succ s =>
        rw [next] at h
        calc n+T < b^(s+1)*(gap (T-(s+1))+2) := (ih hs').2 (by omega)
          _ ≤ b^(s+1)*(b*(gap (T-(s+1+1))+2)) :=
            mul_le_mul_of_nonneg_left h.2 (pow_nonneg (by omega) _)
          _ = b^(s+1+1)*(gap (T-(s+1+1))+2) := by rw [pow_succ]; ring
  intro k hk
  by_cases last : k = T
  · simpa [last] using finish
  have hs : T-k ≤ T := by omega
  have h := backward (T-k) hs
  rw [show T-(T-k)=k by omega] at h
  refine ⟨h.1, ?_⟩
  have hp : b^(T-k) ≤ b^T := pow_le_pow_right₀ (by omega) hs
  have strict := h.2 (by omega)
  have gpos : 0 < gap k := by
    by_contra! hg
    have le := mul_le_mul_of_nonneg_left (show gap k+2 ≤ 2 by omega)
      (pow_nonneg (show 0 ≤ b by omega) (T-k))
    omega
  dsimp [gap] at gpos
  omega

/-- Every endpoint attainable from a normalized seed has a normalized
preimage in every seed residue class modulo `b^p`.
The `k`th earlier position permits a multiple of `b^k` times a unit change
to the seed. Clearing the final digit guarantees the intermediate bounds. -/
theorem prescribe_seed_class (b n x p j target : ℕ) (i : ℕ → ℕ) (r : ℕ → ℤ) (s : ℤ)
    (hb : 1 < b) (hx : x < n)
    (earlier : ∀ k < p, i k < j ∧ (n:ℤ)+i k+1 = (b:ℤ)^(i k+1)*((b:ℤ)^k*r k) ∧
      IsCoprime (r k) (b:ℤ))
    (later : (n:ℤ)+j+1 = (b:ℤ)^(j+1)*s) (wide : 2*b^(j+1) ≤ n+j+1) :
    ∃ w < n, (b:ℤ)^p ∣ ((w:ℤ)-target) ∧ rumorSeq b n w (j+1) = rumorSeq b n x (j+1) := by
  let z (k : ℕ) : ℤ := rumorSeq b n x k
  let d (k : ℕ) : ℤ := (b*rumorSeq b n x k / (k+1+n) : ℕ)
  have hb' : 1 < (b:ℤ) := by exact_mod_cast hb
  have hn' : 0 < (n:ℤ) := by exact_mod_cast (show 0 < n by omega)
  have original_bound (k : ℕ) : rumorSeq b n x k < n+k := by
    cases k with
    | zero => simpa [rumorSeq] using hx
    | succ k =>
      rw [rumorSeq, show k+1+n = n+(k+1) by omega]
      exact Nat.mod_lt _ (by omega)
  have d_bound (k : ℕ) : 0 ≤ d k ∧ d k < b := by
    have lt := original_bound k
    have h : b*rumorSeq b n x k/(k+1+n) < b :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    exact ⟨by positivity, by unfold d; exact_mod_cast h⟩
  have original (k : ℕ) : (b:ℤ)*z k = z (k+1)+d k*((n:ℤ)+k+1) := by
    have he := congrArg (fun u : ℕ => (u : ℤ)) (Nat.mod_add_div (b*rumorSeq b n x k) (k+1+n))
    dsimp [z,d]
    rw [rumorSeq]
    push_cast at he ⊢
    linear_combination -he
  have adjusted (k : ℕ) (hk : k ≤ p) : ∃ v e : ℕ → ℤ,
      (b:ℤ)^k ∣ (v 0-target) ∧ e j = 0 ∧ v (j+1) = z (j+1) ∧
      (∀ l, 0 ≤ e l ∧ e l < b) ∧ (∀ l, (b:ℤ)*v l = v (l+1)+e l*((n:ℤ)+l+1)) := by
    induction k with
    | zero =>
      refine ⟨replaceState b s z d j 0, replaceDigit d j 0, by simp,
        by simp [replaceDigit], by simp [replaceState], ?_,
        replace_step b n s z d j 0 later original⟩
      intro l
      by_cases h : l = j
      · simpa [replaceDigit,h] using And.intro (le_refl (0:ℤ)) (show 0 < (b:ℤ) by omega)
      · simpa [replaceDigit,h] using d_bound l
    | succ k ih =>
      obtain ⟨v,e,⟨y,hy⟩,last,finish,eb,step⟩ := ih (by omega)
      obtain ⟨hij,factor,cop⟩ := earlier k (by omega)
      obtain ⟨c,hc,hcb,⟨g,hg⟩⟩ := select_digit b (r k) y (e (i k)) hb' cop
      let u := replaceState b ((b:ℤ)^k*r k) v e (i k) c
      let d' := replaceDigit e (i k) c
      refine ⟨u,d',⟨g,?_⟩,?_,?_,?_,replace_step b n _ v e (i k) c factor step⟩
      · simp only [u,replaceState, Nat.zero_le, if_true, pow_zero, mul_one]
        rw [pow_succ]
        linear_combination hy + ((b:ℤ)^k)*hg
      · simpa [d',replaceDigit,hij.ne'] using last
      · simpa [u,replaceState,show ¬ j+1 ≤ i k by omega] using finish
      · intro l
        by_cases h : l = i k
        · simpa [d',replaceDigit,h] using And.intro hc hcb
        · simpa [d',replaceDigit,h] using eb l
  obtain ⟨v,e,wb,last,finish,e_bound,second⟩ := adjusted p le_rfl
  have wide' : 2*(b:ℤ)^(j+1) ≤ (n:ℤ)+((j+1:ℕ):ℤ) := by
    exact_mod_cast (show 2*b^(j+1) ≤ n+(j+1) by omega)
  have hfinish : 0 ≤ v (j+1) ∧ v (j+1) < (n:ℤ)+((j+1:ℕ):ℤ) := by
    rw [finish]
    refine ⟨by positivity, ?_⟩
    unfold z
    exact_mod_cast original_bound (j+1)
  have norm : ∀ k ≤ j+1, 0 ≤ v k ∧ v k < (n:ℤ)+k := by
    exact bounds_of_clear_digit b n v e (j+1) hb' hn' (by omega) wide'
      (fun k _ => e_bound k) (fun k _ => second k) (by simpa using last) hfinish
  let w := (v 0).toNat
  have wc : (w:ℤ) = v 0 := Int.toNat_of_nonneg (norm 0 (by omega)).1
  have equiv (k : ℕ) : k ≤ j+1 → (rumorSeq b n w k : ℤ) = v k := by
    induction k with
    | zero => intro _; exact wc
    | succ k ih =>
      intro hk
      have hmod : ((b:ℤ)*v k)%((n:ℤ)+k+1) = v (k+1) := by
        rw [second k, mul_comm (e k), Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (norm _ hk).1]
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (norm _ hk).2
      rw [rumorSeq, Int.natCast_emod, Nat.cast_mul, ih (by omega)]
      push_cast
      rw [show (k:ℤ)+1+n=(n:ℤ)+k+1 by ring, hmod]
  refine ⟨w, ?_, ?_, ?_⟩
  · have := (norm 0 (by omega)).2
    rw [← wc] at this
    exact_mod_cast (show (w:ℤ) < n by simpa using this)
  · rw [wc]
    exact wb
  · have h := equiv (j+1) (by omega)
    rw [finish] at h
    unfold z at h
    exact_mod_cast h

#print axioms prescribe_seed_class

/-- A convenient specialization when the desired seed is a multiple of `b^p`. -/
theorem coalesce_powers (b n x p j : ℕ) (i : ℕ → ℕ) (r : ℕ → ℤ) (s : ℤ)
    (hb : 1 < b) (hx : x < n)
    (earlier : ∀ k < p, i k < j ∧ (n:ℤ)+i k+1 = (b:ℤ)^(i k+1)*((b:ℤ)^k*r k) ∧
      IsCoprime (r k) (b:ℤ))
    (later : (n:ℤ)+j+1 = (b:ℤ)^(j+1)*s) (wide : 2*b^(j+1) ≤ n+j+1) :
    ∃ w < n, b^p ∣ w ∧ rumorSeq b n w (j+1) = rumorSeq b n x (j+1) := by
  obtain ⟨w,hw,div,meet⟩ := prescribe_seed_class b n x p j 0 i r s hb hx earlier later wide
  refine ⟨w,hw,?_,meet⟩
  exact_mod_cast (show (b:ℤ)^p ∣ (w:ℤ) by simpa using div)

#print axioms coalesce_powers

/-- Two suitably divisible moduli suffice for coalescence with a seed
divisible by the base. -/
theorem coalesce (b n x i j : ℕ) (r s : ℤ) (hb : 1 < b) (hx : x < n) (hij : i < j)
    (earlier : (n:ℤ)+i+1 = (b:ℤ)^(i+1)*r) (cop : IsCoprime r (b:ℤ))
    (later : (n:ℤ)+j+1 = (b:ℤ)^(j+1)*s) (wide : 2*b^(j+1) ≤ n+j+1) :
    ∃ w < n, b ∣ w ∧ rumorSeq b n w (j+1) = rumorSeq b n x (j+1) := by
  have h := coalesce_powers b n x 1 j (fun _ => i) (fun _ => r) s hb hx (by
    intro k hk
    have : k=0 := by omega
    subst k
    simpa using And.intro hij (And.intro earlier cop)) later wide
  simpa using h

#print axioms coalesce

/-- The time of the next digit change makes all previous divisibilities
compatible. The starting time may be any positive integer. -/
def switchTime (b start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 => switchTime b start k + b^(switchTime b start k+k)

private theorem time_strict (b start : ℕ) (hb : 1 < b) :
    StrictMono (switchTime b start) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [switchTime]
  have : 0 < b^(switchTime b start k+k) := pow_pos (by omega) _
  omega

private theorem time_difference (b start k p e : ℕ) (hb : 1 < b)
    (he : e ≤ switchTime b start k+k) :
    (b:ℤ)^e ∣ (switchTime b start (k+p):ℤ)-switchTime b start k := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hkp : k ≤ k+p := by omega
    have htime := (time_strict b start hb).monotone hkp
    have hp : e ≤ switchTime b start (k+p)+(k+p) := by omega
    have hpow : (b:ℤ)^e ∣ (b:ℤ)^(switchTime b start (k+p)+(k+p)) := pow_dvd_pow _ hp
    rw [show k+(p+1)=(k+p)+1 by omega,switchTime]
    push_cast
    rw [add_sub_right_comm]
    exact dvd_add ih hpow

/-- On the indicated progression, every endpoint fiber contains a seed from
every residue class modulo the specified power `b^p`. -/
theorem progression_classes (b start p n x target : ℕ) (q : ℤ)
    (hb : 1 < b) (hs : 0 < start) (hx : x < n)
    (event : let T := switchTime b start p; (n:ℤ)+T = (b:ℤ)^T*q)
    (wide : let T := switchTime b start p; 2*b^T ≤ n+T) :
    ∃ w < n, (b:ℤ)^p ∣ ((w:ℤ)-target) ∧ rumorSeq b n w (switchTime b start p) =
      rumorSeq b n x (switchTime b start p) := by
  let t := switchTime b start
  have mono := time_strict b start hb
  have time_pos (k : ℕ) : 0 < t k := hs.trans_le (mono.monotone (Nat.zero_le k))
  let i (k : ℕ) := t k-1
  have index (k : ℕ) : i k+1 = t k := by dsimp [i]; have := time_pos k; omega
  have cast_index (k : ℕ) : (n:ℤ)+i k+1 = (n:ℤ)+t k := by
    have e : (i k:ℤ)+1 = (t k:ℤ) := by exact_mod_cast index k
    rw [add_assoc,e]
  have earlier (k : ℕ) (hk : k < p) : ∃ r : ℤ,
      (n:ℤ)+t k = (b:ℤ)^(t k+k)*r ∧ IsCoprime r (b:ℤ) := by
    let e := t k+k
    have hp : k+1 ≤ p := by omega
    have jump : t (k+1) = t k + b^e := rfl
    have hj : e+1 ≤ t (k+1) := by
      have h := Nat.lt_pow_self (n := e) hb
      rw [jump]
      dsimp [e] at h ⊢
      omega
    have es : e+1 ≤ t (k+1)+(k+1) := by omega
    obtain ⟨u,hu⟩ := time_difference b start (k+1) (p-(k+1)) (e+1) hb es
    rw [Nat.add_sub_of_le hp] at hu
    change (t p:ℤ)-t (k+1) = (b:ℤ)^(e+1)*u at hu
    have div : (b:ℤ)^(e+1) ∣ (b:ℤ)^(t p) := pow_dvd_pow _ (hj.trans (mono.monotone hp))
    obtain ⟨v,hv⟩ := div
    change (n:ℤ)+t p = (b:ℤ)^(t p)*q at event
    rw [hv] at event
    have hj' : (t (k+1):ℤ) = (t k:ℤ)+(b:ℤ)^e := by exact_mod_cast jump
    refine ⟨(b:ℤ)*(v*q-u)-1, ?_, ⟨-1,v*q-u, by ring⟩⟩
    rw [pow_succ] at event hu
    change (n:ℤ)+t k = (b:ℤ)^e*((b:ℤ)*(v*q-u)-1)
    linear_combination event - hu - hj'
  classical
  let r (k : ℕ) : ℤ := if hk : k < p then (earlier k hk).choose else 0
  have factor (k : ℕ) (hk : k < p) :
      i k < i p ∧ (n:ℤ)+i k+1 = (b:ℤ)^(i k+1)*((b:ℤ)^k*r k) ∧
        IsCoprime (r k) (b:ℤ) := by
    have ht : t k < t p := mono hk
    have src := (earlier k hk).choose_spec
    have rc : r k = (earlier k hk).choose := dif_pos hk
    rw [rc]
    refine ⟨by have h₁ := index k; have h₂ := index p; omega, ?_, src.2⟩
    rw [cast_index, index, ← mul_assoc, ← pow_add]
    exact src.1
  have last : (n:ℤ)+i p+1 = (b:ℤ)^(i p+1)*q := by
    rw [cast_index,index]
    exact event
  have hwide : 2*b^(i p+1) ≤ n+i p+1 := by simpa [Nat.add_assoc, index] using wide
  simpa only [index] using prescribe_seed_class b n x p (i p) target i r q hb hx factor last hwide

#print axioms progression_classes

/-- At the same offsets, every seed residue class contains a state that is
already zero at step `switchTime b start p`. -/
theorem zeros_in_every_class (b start p n target : ℕ) (q : ℤ)
    (hb : 1 < b) (hs : 0 < start) (hn : 0 < n)
    (event : let T := switchTime b start p; (n:ℤ)+T = (b:ℤ)^T*q)
    (wide : let T := switchTime b start p; 2*b^T ≤ n+T) :
    ∃ w < n, (b:ℤ)^p ∣ ((w:ℤ)-target) ∧ rumorSeq b n w (switchTime b start p) = 0 := by
  have zero (k : ℕ) : rumorSeq b n 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [rumorSeq,ih]
  simpa only [zero] using progression_classes b start p n 0 target q hb hs hn event wide

#print axioms zeros_in_every_class

/-- For any specified power `b^p`, a cofinal arithmetic progression of
offsets admits simultaneous coalescence into seeds divisible by that power. -/
theorem progression (b start p n x : ℕ) (q : ℤ) (hb : 1 < b) (hs : 0 < start) (hx : x < n)
    (event : let T := switchTime b start p; (n:ℤ)+T = (b:ℤ)^T*q)
    (wide : let T := switchTime b start p; 2*b^T ≤ n+T) :
    ∃ w < n, b^p ∣ w ∧ rumorSeq b n w (switchTime b start p) =
      rumorSeq b n x (switchTime b start p) := by
  obtain ⟨w,hw,div,meet⟩ := progression_classes b start p n x 0 q hb hs hx event wide
  refine ⟨w,hw,?_,meet⟩
  exact_mod_cast (show (b:ℤ)^p ∣ (w:ℤ) by simpa using div)

#print axioms progression

/-- A state divisible by `b^p` is reached from `p` rows earlier using only
quotient zero. -/
theorem earlier_seed (b n w p : ℕ) (hb : 1 < b) (hp : p < n) (hw : w < n)
    (dvd : b^p ∣ w) : ∃ y, rumorSeq b (n-p) y p = w := by
  induction p generalizing n w with
  | zero => exact ⟨w,rfl⟩
  | succ p ih =>
    obtain ⟨v,hv⟩ := dvd
    let u := b^p*v
    have hwu : w = b*u := by dsimp [u]; rw [hv,pow_succ]; ring
    have hl : u < n-1 := by
      by_contra! le
      have h := Nat.mul_le_mul_right u (show 2 ≤ b by omega)
      omega
    obtain ⟨y,hy⟩ := ih (n := n-1) (w := u) (by omega) hl ⟨v,rfl⟩
    refine ⟨y,?_⟩
    rw [show n-(p+1)=n-1-p by omega,rumorSeq,hy,← hwu,
      show p+1+(n-1-p)=n by omega, Nat.mod_eq_of_lt hw]

private theorem restart (b n x u v : ℕ) :
    rumorSeq b n x (u+v) = rumorSeq b (n+u) (rumorSeq b n x u) v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change (b*rumorSeq b n x (u+v))%(u+v+1+n) =
      (b*rumorSeq b (n+u) (rumorSeq b n x u) v)%(v+1+(n+u))
    rw [ih,show u+v+1+n=v+1+(n+u) by omega]

/-- At the indicated offsets an orbit from `n` joins an orbit from `n-p`
after `switchTime b start p` steps. -/
theorem descend (b start p n x : ℕ) (q : ℤ) (hb : 1 < b) (hs : 0 < start)
    (hp : p < n) (hx : x < n)
    (event : let T := switchTime b start p; (n:ℤ)+T = (b:ℤ)^T*q)
    (wide : let T := switchTime b start p; 2*b^T ≤ n+T) :
    ∃ y, rumorSeq b (n-p) y (p+switchTime b start p) =
      rumorSeq b n x (switchTime b start p) := by
  obtain ⟨w,hw,hd,meet⟩ := progression b start p n x q hb hs hx event wide
  obtain ⟨y,hy⟩ := earlier_seed b n w p hb hp hw hd
  refine ⟨y,?_⟩
  rw [restart,hy,show n-p+p=n by omega,meet]

#print axioms descend

/-- The first positive aligned seed at an offset just below a power of `b`
has an exact first-zero time. -/
theorem power_anchor (b p T : ℕ) (hb : 1 < b) (hp : 0 < p) (hT : 0 < T) :
    let n := b^(p+T)-T
    rumorSeq b n (b^p) T = 0 ∧ ∀ k < T, rumorSeq b n (b^p) k = b^(p+k) := by
  let P := b^(p+T)
  let n := P-T
  have tP : T ≤ P := by
    have h := Nat.lt_pow_self (n := p+T) hb
    omega
  have lt (k : ℕ) (hk : k < T) : b^(p+k) < k+n := by
    let r := T-k
    let A := b^(p+k)
    have h₁ : 1 < A := by
      have h := Nat.lt_pow_self (n := p+k) hb
      dsimp [A]
      omega
    have h₂ : r < b^r := Nat.lt_pow_self hb
    have h₃ := Nat.mul_le_mul_left A (show r+1 ≤ b^r by omega)
    have h₄ := Nat.mul_le_mul_right r (show 2 ≤ A by omega)
    have h₅ : A*b^r=P := by
      dsimp [A,r,P]
      rw [← pow_add,show p+k+(T-k)=p+T by omega]
    have h₆ : A+r < A*b^r := by
      rw [Nat.mul_add,Nat.mul_one] at h₃
      rw [Nat.two_mul] at h₄
      have : 0 < r := by dsimp [r]; omega
      omega
    dsimp [r,n] at h₆ ⊢
    rw [h₅] at h₆
    change A < k+(P-T)
    omega
  have before_zero (k : ℕ) (hk : k < T) : rumorSeq b n (b^p) k = b^(p+k) := by
    induction k with
    | zero => simp [rumorSeq]
    | succ k ih =>
      rw [rumorSeq,ih (by omega),← pow_succ',Nat.add_assoc]
      exact Nat.mod_eq_of_lt (lt (k+1) hk)
  change rumorSeq b n (b^p) T = 0 ∧ ∀ k < T, rumorSeq b n (b^p) k = b^(p+k)
  refine ⟨?_,before_zero⟩
  obtain ⟨k,hk⟩ : ∃ k, T=k+1 := ⟨T-1,by omega⟩
  have last : rumorSeq b n (b^p) (k+1) = 0 := by
    rw [rumorSeq,before_zero k (by omega),← pow_succ',Nat.add_assoc,← hk,
      show T+n=P by dsimp [n]; omega]
    exact Nat.mod_self P
  simpa only [← hk] using last

#print axioms power_anchor

/-- A cofinal family of checkpoints with arbitrary prescribed seed divisibility
and an explicit terminating smallest positive seed. -/
theorem checkpoint (b start p : ℕ) (hb : 1 < b) (hs : 0 < start) (hp : 0 < p) :
    let T := switchTime b start p
    let n := b^(p+T)-T
    rumorSeq b n (b^p) T = 0 ∧
      ∀ x < n, ∃ w < n, b^p ∣ w ∧ rumorSeq b n w T = rumorSeq b n x T := by
  let T := switchTime b start p
  let n := b^(p+T)-T
  have hT : 0 < T := hs.trans_le ((time_strict b start hb).monotone (Nat.zero_le p))
  have sum : n+T = b^(p+T) := by
    have h := Nat.lt_pow_self (n := p+T) hb
    dsimp [n]
    omega
  refine ⟨(power_anchor b p T hb hp hT).1,?_⟩
  intro x hx
  have event : (n:ℤ)+T = (b:ℤ)^T*(b:ℤ)^p := by
    exact_mod_cast (show n+T = b^T*b^p by rw [sum, pow_add, mul_comm])
  have wide : 2*b^T ≤ n+T := by
    have h := Nat.lt_pow_self (n := p) hb
    rw [sum,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  exact progression b start p n x ((b:ℤ)^p) hb hs hx event wide

#print axioms checkpoint

end A177356TwoSwitches
