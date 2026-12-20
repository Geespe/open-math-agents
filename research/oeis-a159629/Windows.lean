import Foundation

/-!
Local tests for the conjecture in OEIS A159629.
The source word has length 2*k. Its first position has index zero.
The words are repeated cyclically solely for the local tests.
-/
namespace OMA.S_oeis_a159629

open Finset

def Packed (k r : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, Monotone u ∧ ∀ i < 2*k,
    u i ≤ 2*r-2*k ∧ c (k^2+1+i) = c (r^2+1+(i+u i))

/-- A greedy walk above r² that reaches the next square within the
    target block supplies an ordered packing. -/
theorem packed_of_cross {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (ha : r^2 ≤ seq (m^2) (k^2-1))
    (hb : seq (m^2) ((k+1)^2-1) ≤ (r+1)^2) : Packed k r := by
  let f (i : ℕ) := seq (m^2) (k^2-1+i)
  have step (i : ℕ) : f i < f (i+1) := seq_strictMono _ (by omega)
  have lo (i : ℕ) : r^2+i ≤ f i := by
    induction i with
    | zero => exact ha
    | succ i ih => have := step i; omega
  let d (j : ℕ) := f j - (r^2+j)
  have hd : Monotone d := by
    apply monotone_nat_of_le_succ
    intro j
    have := step j
    dsimp [d]
    omega
  have hp : 0 < k^2 := pow_pos hk _
  have he : f (2*k+1) ≤ r^2+2*r+1 := by
    unfold f
    rw [show k^2-1+(2*k+1) = (k+1)^2-1 by
      rw [show (k+1)^2 = k^2+2*k+1 by ring]; omega]
    exact hb.trans_eq (by ring)
  refine ⟨fun i => d (i+1), fun _ _ hij => hd (Nat.succ_le_succ hij), ?_⟩
  intro i hi
  have hu := hd (show i+1 ≤ 2*k+1 by omega)
  have hu' := lo (i+1)
  dsimp [d] at hu ⊢
  refine ⟨by omega, ?_⟩
  rw [show r^2+1+(i+(f (i+1)-(r^2+(i+1)))) = f (i+1) by omega]
  exact (congrArg c (show k^2+1+i = k^2-1+(i+1)+1 by omega)).trans
    (seq_color_of_square_seed hm _).symm

theorem packed_forced {m k d : ℕ} (hm : 0 < m) (hk : 0 < k)
    (ha : (2*k+d)^2 ≤ seq (m^2) (k^2-1))
    (hb : seq (m^2) ((k+1)^2-1) < (2*(k+1)+d)^2) :
    Packed k (2*k+d) := by
  obtain ⟨s,_,hs⟩ := seq_square_at_square hm (k := k+1) (by omega)
  apply packed_of_cross hm hk ha
  rw [← hs] at hb ⊢
  apply Nat.pow_le_pow_left
  by_contra! h
  exact (not_le_of_gt hb) (Nat.pow_le_pow_left (by omega) _)

/-- Every merger has to cross the chosen level, starting from any
    square at which the walk is still above it. -/
theorem packing_after {m K d : ℕ} (hm : 0 < m) (hK : 0 < K) (hd : 0 < d)
    (ha : (2*K+d)^2 ≤ seq (m^2) (K^2-1))
    {n : ℕ} (hn : 0 < n) (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ k ≥ K, k^2 < n ∧ Packed k (2*k+d) := by
  by_contra! h
  have early (j : ℕ) (hj : 0 < j)
      (hu : (2*j+d)^2 ≤ seq (m^2) (j^2-1)) : j^2 < n := by
    by_contra! hl
    rw [seq_eq_of_eq_later he (show n-1 ≤ j^2-1 by omega)] at hu
    have hc := seq_base_upper (j^2-1)
    rw [Nat.sub_add_cancel (pow_pos hj 2)] at hc
    nlinarith
  have all (j : ℕ) (hj : K ≤ j) : (2*j+d)^2 ≤ seq (m^2) (j^2-1) := by
    induction j, hj using Nat.le_induction with
    | base => exact ha
    | succ j hj ih =>
      by_contra! hl
      exact h j hj (early j (by omega) ih) (packed_forced hm (by omega) ih hl)
  have hh := early (K+n) (by omega) (all _ (by omega))
  exact (not_le_of_gt hh) ((Nat.le_add_left n K).trans (Nat.le_self_pow (by decide) _))

theorem packings_unbounded (h : type_of% @OMA.S_oeis_a159629.main)
    (d : ℕ) (hd : 0 < d) (K : ℕ) : ∃ k ≥ K, Packed k (2*k+d) := by
  let m := K+d+2
  have hm : 2 < m := by unfold m; omega
  obtain ⟨N,hN⟩ := h m hm
  have ha : (2*(K+1)+d)^2 ≤ seq (m^2) ((K+1)^2-1) :=
    (Nat.pow_le_pow_left (show 2*(K+1)+d ≤ m+(K+1)-1 by unfold m; omega) 2).trans
      (seq_seed_square_lower m (K+1) (by omega) (by omega))
  obtain ⟨k,hk,_,hp⟩ := packing_after (by omega) (by omega) hd ha
    (by omega : 0 < N+1) (hN _ (by omega))
  exact ⟨k,by omega,hp⟩

noncomputable def letter (k i : ℕ) := c (k^2+1+i%(2*k))

/-- An independent test for the source window i through i+h. The target
    positions are j+i+v(j) in the repeated word. The endpoints of v are
    constrained to the interval from t-B through t. -/
def LocalMatch (k r i h B t : ℕ) : Prop :=
  ∃ v : ℕ → ℕ, MonotoneOn v (Set.Iic h) ∧ v 0 ≤ 2*r-2*k ∧
    t ≤ v 0+B ∧ v h ≤ t ∧
    ∀ j ≤ h, letter k (i+j) = letter r (i+j+v j)

noncomputable def hits (k r i h B : ℕ) : Finset ℕ := by
  classical
  exact (range (2*r-2*k+B+1)).filter (LocalMatch k r i h B)

noncomputable def totalHits (k r h B : ℕ) :=
  ∑ i ∈ range (2*k), (hits k r i h B).card

/-- Lift a putative packing to two laps. -/
theorem lift_packing {k r : ℕ} (hkr : k ≤ r) (p : Packed k r) :
    ∃ w : ℕ → ℕ, MonotoneOn w (Set.Iio (2*k+2*k)) ∧
      (∀ i < 2*k, w i ≤ 2*r-2*k ∧ w (2*k+i) = w i + (2*r-2*k)) ∧
      ∀ i < 2*k+2*k, letter k i = letter r (i+w i) := by
  obtain ⟨u,hu,hm⟩ := p
  let w (i : ℕ) := if i < 2*k then u i else u (i-2*k)+(2*r-2*k)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    by_cases a : i < 2*k
    · by_cases b : j < 2*k
      · simpa [w,a,b] using hu hij
      · have := (hm i a).1
        simp only [w,if_pos a,if_neg b]
        omega
    · have b : ¬ j < 2*k := by omega
      simp only [w,if_neg a,if_neg b]
      exact Nat.add_le_add_right (hu (by omega)) _
  · intro i hi
    simp only [w,if_pos hi,if_neg (show ¬ 2*k+i < 2*k by omega), Nat.add_sub_cancel_left]
    exact ⟨(hm i hi).1, trivial⟩
  · intro i hi
    unfold letter
    by_cases a : i < 2*k
    · obtain ⟨hl,he⟩ := hm i a
      rw [show w i = u i by simp [w,a], Nat.mod_eq_of_lt a,
        Nat.mod_eq_of_lt (show i+u i < 2*r by omega)]
      exact he
    · let j := i-2*k
      have hj : j < 2*k := by dsimp [j]; omega
      obtain ⟨hl,he⟩ := hm j hj
      have e₁ : i % (2*k) = j := by
        rw [show i = j+2*k by dsimp [j]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have e₂ : i+w i = j+u j+2*r := by
        dsimp [w,j]
        rw [if_neg a]
        omega
      rw [e₁,e₂,Nat.add_mod_right,Nat.mod_eq_of_lt (show j+u j < 2*r by omega)]
      exact he

theorem lap_sum {n h D : ℕ} {w : ℕ → ℕ} (hh : h ≤ n)
    (hw : ∀ i < n, w (n+i) = w i + D) :
    (∑ i ∈ range n, w (i+h)) = (∑ i ∈ range n, w i) + h*D := by
  have he := sum_range_add w n h
  have he' := sum_range_add w h n
  have hx : (∑ i ∈ range h, w (n+i)) = (∑ i ∈ range h, w i) + h*D := by
    calc
      _ = ∑ i ∈ range h, (w i+D) := sum_congr rfl fun i hi => hw i ((mem_range.mp hi).trans_le hh)
      _ = _ := by simp [sum_add_distrib]
  rw [hx, Nat.add_comm n h,he'] at he
  simp_rw [Nat.add_comm h _] at he
  omega

/-- A full packing forces many independently testable pairs.
    Wrapping permits all source origins without an endpoint loss. -/
theorem hits_bound {k r h : ℕ} (hkr : k ≤ r) (p : Packed k r) (hh : h ≤ 2*k)
    (B : ℕ) :
    2*k*(B+1) ≤ totalHits k r h B + h*(2*r-2*k) := by
  classical
  obtain ⟨w,hw,hper,hc⟩ := lift_packing hkr p
  have lower (i : ℕ) (hi : i ∈ range (2*k)) :
      B+1+w i ≤ (hits k r i h B).card + w (i+h) := by
    have hi' := mem_range.mp hi
    have h₀ := (hper i hi').1
    have inc : Icc (w (i+h)) (w i+B) ⊆ hits k r i h B := by
      intro t ht
      obtain ⟨hl,hu⟩ := mem_Icc.mp ht
      unfold hits
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun j => w (i+j), ?_, ?_, ?_, hl, ?_⟩
      · intro a ha b hb hab
        change a ≤ h at ha
        change b ≤ h at hb
        exact hw (show i+a < 2*k+2*k by omega) (show i+b < 2*k+2*k by omega) (by omega)
      · exact h₀
      · exact hu
      · intro j hj
        exact hc _ (by omega)
    have := card_le_card inc
    rw [Nat.card_Icc] at this
    omega
  have hs := sum_le_sum lower
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_add_distrib,
    lap_sum hh (fun i hi => (hper i hi).2)] at hs
  unfold totalHits
  omega

/-- A complementary certificate can use one lower bound for the number
of skips at each source origin, independent of the chosen target start. -/
def CostBound (k r i h L : ℕ) : Prop :=
  ∀ v : ℕ → ℕ, MonotoneOn v (Set.Iic h) → v 0 ≤ 2*r-2*k →
    (∀ j ≤ h, letter k (i+j) = letter r (i+j+v j)) → L + v 0 ≤ v h

theorem cost_sum_bound {k r h : ℕ} (hkr : k ≤ r) (p : Packed k r) (hh : h ≤ 2*k)
    (a : ℕ → ℕ) (ha : ∀ i < 2*k, CostBound k r i h (a i)) :
    (∑ i ∈ range (2*k), a i) ≤ h*(2*r-2*k) := by
  obtain ⟨w,hw,hper,hc⟩ := lift_packing hkr p
  have lower (i : ℕ) (hi : i ∈ range (2*k)) : a i + w i ≤ w (i+h) := by
    have hi' := mem_range.mp hi
    refine ha i hi' (fun j => w (i+j)) ?_ (hper i hi').1 (fun j hj => hc _ (by omega))
    intro x hx y hy hxy
    change x ≤ h at hx
    change y ≤ h at hy
    exact hw (show i+x < 2*k+2*k by omega) (show i+y < 2*k+2*k by omega) (by omega)
  have hs := sum_le_sum lower
  rw [sum_add_distrib, lap_sum hh (fun i hi => (hper i hi).2)] at hs
  omega

/-- Two windows of k+1 letters starting half a lap apart. The shared
endpoint is charged only once. Each may independently choose its origin. -/
theorem opposite_bound {k r i A B : ℕ} (hkr : k ≤ r) (p : Packed k r) (hi : i < k)
    (ha : CostBound k r i k A) (hb : CostBound k r (i+k) k B) :
    A+B ≤ 2*r-2*k := by
  obtain ⟨w,hw,hper,hc⟩ := lift_packing hkr p
  have aux (s L : ℕ) (hs : s < 2*k) (hl : CostBound k r s k L) :
      L + w s ≤ w (s+k) := by
    refine hl (fun j => w (s+j)) ?_ (hper s hs).1 ?_
    · intro x hx y hy hxy
      change x ≤ k at hx
      change y ≤ k at hy
      exact hw (show s+x < 2*k+2*k by omega) (show s+y < 2*k+2*k by omega) (by omega)
    · intro j hj
      exact hc _ (by omega)
  have h₁ := aux i A (by omega) ha
  have h₂ := aux (i+k) B (by omega) hb
  rw [show i+k+k=2*k+i by omega, (hper i (by omega)).2] at h₂
  omega

theorem window_refutation
    (bad : ∃ d > 0, ∃ K : ℕ, ∀ k ≥ K, ∃ h ≤ 2*k, ∃ B : ℕ,
      totalHits k (2*k+d) h B + h*(2*k+2*d) < 2*k*(B+1)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  rintro H
  obtain ⟨d,hd,K,hK⟩ := bad
  obtain ⟨k,hk,p⟩ := packings_unbounded H d hd K
  obtain ⟨h,hh,B,hb⟩ := hK k hk
  have := hits_bound (by omega) p hh B
  rw [show 2*(2*k+d)-2*k = 2*k+2*d by omega] at this
  omega

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.window_refutation

