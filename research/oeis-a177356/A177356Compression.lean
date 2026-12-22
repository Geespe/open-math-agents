import OMAStatements.S_oeis_a177356

/-! Bounds on the number of normalized starts giving a prescribed endpoint.
The cost of a block is computed entirely from its length and the offset
modulo a power of the base. All time indices are elapsed steps. -/

namespace RumorCompression
open OMA.S_oeis_a177356 (rumorSeq)
open Finset

def weight (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, u => b * weight b t (u / b) + (t+1) * (u % b)

def price (b n t u : ℕ) := n*u + weight b t u

def arrivals (b n t y : ℕ) :=
  (range n).filter fun x => rumorSeq b n x t = y

def bin (b n t y : ℕ) :=
  (range (b^t)).filter fun u => (price b n t u + y) % (b^t) = 0

def peak (b n t : ℕ) :=
  (range (b^t)).sup fun y => (bin b n t y).card

variable {b n t x y : ℕ}

theorem bounded (hx : x < n) (t : ℕ) : rumorSeq b n x t < t+n := by
  cases t with
  | zero => simpa [rumorSeq] using hx
  | succ k => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)

theorem encode (hb : 1 < b) (hx : x < n) (t : ℕ) :
    ∃ u < b^t, b^t*x = price b n t u + rumorSeq b n x t := by
  induction t with
  | zero => exact ⟨0,by simp,by simp [price,weight,rumorSeq]⟩
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    let z := rumorSeq b n x t
    let m := t+1+n
    let d := b*z / m
    have hz : z < m := by
      have := bounded (b:=b) hx t
      dsimp [m,z]
      omega
    have hd : d < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      (Nat.mul_lt_mul_of_pos_left hz (by omega))
    refine ⟨d + b*u,?_,?_⟩
    · rw [pow_succ']
      have h := Nat.mul_le_mul_left b hu
      rw [Nat.mul_succ] at h
      omega
    · have hdiv : (d+b*u)/b = u := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt hd,zero_add]
      have hmod : (d+b*u)%b = d := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
      rw [price,weight,hdiv,hmod,rumorSeq,pow_succ']
      rw [price] at he
      change b^t*x = n*u + weight b t u + z at he
      have hs : b*z % m + m*d = b*z := Nat.mod_add_div _ _
      change b*b^t*x = n*(d+b*u)+(b*weight b t u + (t+1)*d) + b*z%m
      dsimp [m] at hs ⊢
      nlinarith only [congrArg (fun q : ℕ => b*q) he,hs]

theorem arrivals_le (hb : 1 < b) (n t y : ℕ) :
    (arrivals b n t y).card ≤ peak b n t := by
  let S := arrivals b n t y
  have hpow : 0 < b^t := pow_pos (by omega) _
  have witness (x : ℕ) (hx : x ∈ S) :
      ∃ u < b^t, b^t*x = price b n t u + y := by
    obtain ⟨hx',r⟩ := mem_filter.mp hx
    obtain ⟨u,hu,he⟩ := encode (b:=b) hb (mem_range.mp hx') t
    rw [r] at he
    exact ⟨u,hu,he⟩
  choose! f hf he using witness
  refine le_trans (b := (bin b n t (y % b^t)).card) ?_
    (Finset.le_sup (f := fun w => (bin b n t w).card)
      (mem_range.mpr (Nat.mod_lt _ hpow)))
  apply card_le_card_of_injOn f
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (hf x hx),?_⟩
    rw [Nat.add_mod_mod,← he x hx,Nat.mul_mod_right]
  · intro x hx x' hx' e
    apply Nat.eq_of_mul_eq_mul_left hpow
    rw [he x hx,he x' hx',e]

theorem peak_period (b n n' t : ℕ) (h : n ≡ n' [MOD b^t]) :
    peak b n t = peak b n' t := by
  have e (y : ℕ) : bin b n t y = bin b n' t y := by
    ext u
    have hm := ((h.mul_right u).add_right (weight b t u)).add_right y
    unfold bin
    rw [mem_filter,mem_filter]
    unfold Nat.ModEq at hm
    simp only [price,hm]
  simp only [peak,e]

theorem restart (b n x t s : ℕ) :
    rumorSeq b n x (t+s) = rumorSeq b (t+n) (rumorSeq b n x t) s := by
  induction s with
  | zero => simp [rumorSeq]
  | succ s ih =>
    rw [← Nat.add_assoc,rumorSeq,ih]
    conv => rhs; rw [rumorSeq]
    rw [show t+s+1+n=s+1+(t+n) by omega]

theorem split_bound (b n t s y L : ℕ)
    (h : ∀ w, (arrivals b n t w).card ≤ L) :
    (arrivals b n (t+s) y).card ≤ L * (arrivals b (t+n) s y).card := by
  apply card_le_mul_card_image_of_maps_to (f := fun x => rumorSeq b n x t)
  · intro x hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    rw [restart] at he
    exact mem_filter.mpr ⟨mem_range.mpr (bounded (mem_range.mp hr) t),he⟩
  · intro w _
    refine le_trans (card_le_card ?_) (h w)
    intro x hx
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩

/-- The bound with k complete blocks of length t and a remainder r. -/
theorem tiles (hb : 1 < b) (n t k r y : ℕ) :
    (arrivals b n (k*t+r) y).card ≤
      (∏ j ∈ range k, peak b (j*t+n) t) * b^r := by
  have tail (m : ℕ) :
      (arrivals b m r y).card ≤ b^r := by
    refine (arrivals_le hb m r y).trans ?_
    apply Finset.sup_le
    intro i _
    exact (card_filter_le _ _).trans (le_of_eq (card_range _))
  have full (a : ℕ) : ∀ w, (arrivals b n (a*t) w).card ≤
      ∏ j ∈ range a, peak b (j*t+n) t := by
    induction a with
    | zero =>
      intro w
      simp only [zero_mul,range_zero,prod_empty]
      apply Finset.card_le_one.mpr
      intro u hu v hv
      simpa [arrivals,rumorSeq] using (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    | succ a ih =>
      intro w
      rw [Nat.succ_mul,prod_range_succ]
      exact (split_bound b n (a*t) t w _ ih).trans
        (Nat.mul_le_mul_left _ (arrivals_le hb _ _ _))
  exact (split_bound b n (k*t) r y _ (full k)).trans (Nat.mul_le_mul_left _ (tail _))

/-- A lower bound on the number of distinct states occupied at the end. -/
theorem image_bound (hb : 1 < b) (n t k r : ℕ) :
    n ≤ ((∏ j ∈ range k, peak b (j*t+n) t) * b^r) *
      ((range n).image fun x => rumorSeq b n x (k*t+r)).card := by
  simpa only [card_range] using
    (card_le_mul_card_image (f := fun x => rumorSeq b n x (k*t+r)) (range n)
      ((∏ j ∈ range k, peak b (j*t+n) t) * b^r) (fun w _ => tiles hb n t k r w))


/-! Algebra behind the moment estimate. Here I labels positions in a tuple,
not the distinct low words. Repetitions are allowed. -/

theorem charge {I : Type} [Fintype I] (d g : I → ℕ)
    (mixed : ∃ i j, d i ≠ d j) :
    (∏ i, g i) ≤ ∑ i, ∑ j, if d i = d j then 0 else g i ^ (Fintype.card I - 1) * g j := by
  classical
  obtain ⟨a,c,hac⟩ := mixed
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ : Finset I) g ⟨a,mem_univ _⟩
  obtain ⟨j,hij⟩ : ∃ j, d i ≠ d j := by
    by_cases h : d i = d a
    · exact ⟨c,by rwa [h]⟩
    · exact ⟨a,h⟩
  have hj : j ∈ (univ : Finset I) := mem_univ _
  have bound : (∏ k ∈ univ.erase j, g k) ≤ g i ^ (Fintype.card I - 1) := by
    calc
      _ ≤ ∏ _k ∈ univ.erase j, g i :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => hmax k (mem_univ _))
      _ = _ := by rw [prod_const,card_erase_of_mem hj,card_univ]
  refine le_trans ?_ (single_le_sum (f := fun k =>
      ∑ j, if d k = d j then 0 else g k ^ (Fintype.card I - 1) * g j)
      (fun _ _ => Nat.zero_le _) hi)
  refine le_trans ?_ (single_le_sum (f := fun k =>
      if d i = d k then 0 else g i ^ (Fintype.card I - 1) * g k)
      (fun _ _ => Nat.zero_le _) hj)
  rw [if_neg hij,← prod_erase_mul _ _ hj]
  exact Nat.mul_le_mul_right _ bound

section
variable {R : Type} [CommRing R] [Fintype R]

/-- Even when v-u is not a unit, the inner sum over shifts only
needs a bound on averages of the histogram along cosets. -/
theorem pair_shift (u v a c : R) (f g : R → ℕ) :
    (∑ r : R, ∑ y : R, f (y+r*u+a) * g (y+r*v+c)) =
      ∑ z : R, f z * ∑ r : R, g (z+r*(v-u)+(c-a)) := by
  calc
    _ = ∑ r : R, ∑ z : R, f z * g (z+r*(v-u)+(c-a)) := by
      apply sum_congr rfl
      intro r _
      apply Fintype.sum_equiv (Equiv.addRight (r*u+a))
      intro y
      change f (y+r*u+a) * g (y+r*v+c) =
        f (y+(r*u+a)) * g (y+(r*u+a)+r*(v-u)+(c-a))
      congr 2 <;> ring
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem pair_bound (u v a c : R) (f g : R → ℕ) (B : ℕ)
    (h : ∀ x : R, (∑ r : R, g (x+r*(v-u))) ≤ B) :
    (∑ r : R, ∑ y : R, f (y+r*u+a) * g (y+r*v+c)) ≤ (∑ z, f z) * B := by
  rw [pair_shift,sum_mul]
  refine sum_le_sum fun z _ => Nat.mul_le_mul_left _ ?_
  simpa only [add_right_comm z (c-a)] using h (z+(c-a))

theorem pair_independent (u v a c : R) (f g : R → ℕ) (h : IsUnit (v-u)) :
    (∑ r : R, ∑ y : R, f (y+r*u+a) * g (y+r*v+c)) = (∑ z, f z) * ∑ z, g z := by
  rw [pair_shift,sum_mul]
  apply sum_congr rfl
  intro z _
  have hbij : Function.Bijective (fun r : R => z+r*(v-u)+(c-a)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro i j e
    exact h.mul_right_cancel (add_left_cancel (add_right_cancel e))
  have e := Equiv.sum_comp (Equiv.ofBijective _ hbij) g
  exact congrArg (fun t => f z * t) e

end

end RumorCompression

