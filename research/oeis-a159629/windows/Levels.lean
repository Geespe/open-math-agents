import Windows
import Cutoffs

/-!
Cyclic matching tests and a two-sided alternative for seed 25.
A missing residue refutes a proposed one-block match.
-/
namespace OMA.S_oeis_a159629
open Finset

/-- Over a lap the height F decreases by P. For every residue class modulo P,
take the last position above a threshold just below the maximum. -/
theorem last_above {n P : ℕ} (hn : 0 < n) (F : ℕ → ℕ)
    (hF : ∀ i < n, F (n+i)+P = F i) {a : ℕ} (ha : a < P) :
    ∃ i < n, ∃ z : ℕ, a+P*z < F i ∧
      ∀ h : ℕ, 0 < h → h ≤ n → F (i+h) ≤ a+P*z := by
  have ne : (range n).Nonempty := ⟨0,mem_range.mpr hn⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range n) F ne
  have hP := hF b (mem_range.mp hb)
  let z := (F b-1-a)/P
  let t := a+P*z
  have hlo : t < F b := by
    have := Nat.mul_div_le (F b-1-a) P
    dsimp [t,z]
    omega
  have hhi : F b ≤ t+P := by
    have hm := Nat.mod_lt (F b-1-a) (show 0 < P by omega)
    have hd := Nat.mod_add_div (F b-1-a) P
    dsimp [t,z]
    omega
  let S := (range n).filter fun j => t < F j
  have hs : S.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hlo⟩⟩
  let i := S.max' hs
  obtain ⟨hi,ht⟩ := mem_filter.mp (show i ∈ S from max'_mem S hs)
  have hil := mem_range.mp hi
  refine ⟨i,hil,z,ht,?_⟩
  intro h hp hu
  change F (i+h) ≤ t
  by_cases hh : i+h < n
  · by_contra! he
    have hm : i+h ≤ i := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr hh,he⟩)
    omega
  · have h' : i+h-n < n := by omega
    have he := hF (i+h-n) h'
    rw [show n+(i+h-n)=i+h by omega] at he
    have := hmax _ (mem_range.mpr h')
    omega

/-- One common match for all prefixes of length up to H+1. The starting
height minus the positive slack s has the specified residue a modulo P.
Here p/q is the allowed number of skips per source step. -/
def Covers (k r p q P H a : ℕ) : Prop :=
  ∃ i < 2*k, ∃ u s z : ℕ, u ≤ 2*r-2*k ∧ 0 < s ∧ s ≤ p ∧
    q*u+p*(2*k+2*k-i) = a+P*z+s ∧
    ∃ v : ℕ → ℕ, MonotoneOn v (Set.Iic H) ∧ v 0 = u ∧
      (∀ j ≤ H, letter k (i+j) = letter r (i+j+v j)) ∧
      ∀ j : ℕ, 0 < j → j ≤ H → s+q*v j ≤ q*u+p*j

theorem covers_of_packed {k r : ℕ} (hk : 0 < k) (hr : k ≤ r) (hp : Packed k r)
    {p q P H a : ℕ} (hd : q*(2*r-2*k)+P = p*(2*k)) (hh : H ≤ 2*k) (ha : a < P) :
    Covers k r p q P H a := by
  obtain ⟨w,hw,hper,hc⟩ := lift_packing hr hp
  let n := 2*k
  let F (j : ℕ) := q*w j+p*(n+n-j)
  have hF : ∀ i < n, F (n+i)+P = F i := by
    intro i hi
    have he := (hper i hi).2
    change w (n+i) = w i + (2*r-2*k) at he
    unfold F
    rw [he, Nat.mul_add q, show n+n-(n+i)=n-i by omega,
      show n+n-i=n+(n-i) by omega, Nat.mul_add p n]
    change q*(2*r-2*k)+P = p*n at hd
    omega
  obtain ⟨i,hi,z,ht,hnext⟩ := last_above (show 0 < n by unfold n;omega) F hF ha
  let s := F i - (a+P*z)
  have hs : 0 < s := by unfold s;omega
  have eq : F i = a+P*z+s := by unfold s;omega
  have hb (j : ℕ) (hj : 0 < j) (hl : j ≤ n) :
      s+q*w (i+j) ≤ q*w i+p*j := by
    have he := hnext j hj hl
    have ht' := eq
    unfold F at he ht'
    rw [show n+n-i=n+n-(i+j)+j by omega, Nat.mul_add] at ht'
    omega
  have sl : s ≤ p := by
    have hm : w i ≤ w (i+1) :=
      hw (show i < 2*k+2*k by unfold n at *;omega)
        (show i+1 < 2*k+2*k by unfold n at *;omega) (by omega)
    have := Nat.mul_le_mul_left q hm
    have hl := hb 1 (by decide) (by omega)
    rw [Nat.mul_one] at hl
    omega
  refine ⟨i,hi,w i,s,z,(hper i hi).1,hs,sl,eq,fun j => w (i+j),?_,rfl,?_,?_⟩
  · intro x hx y hy hxy
    change x ≤ H at hx
    change y ≤ H at hy
    change i < 2*k at hi
    exact hw (show i+x < 2*k+2*k by omega) (show i+y < 2*k+2*k by omega) (by omega)
  · intro j hj
    change i < 2*k at hi
    exact hc _ (by omega)
  · exact fun j hj hu => hb j hj (hu.trans hh)

/-- All the tests that use only the first H steps. -/
def Complete (k r H : ℕ) : Prop :=
  ∀ p q P : ℕ, q*(2*r-2*k)+P = p*(2*k) → ∀ a < P, Covers k r p q P H a

theorem complete_of_packed {k r H : ℕ} (hk : 0 < k) (hr : k ≤ r)
    (hp : Packed k r) (hh : H ≤ 2*k) : Complete k r H :=
  fun _ _ _ hd _ ha => covers_of_packed hk hr hp hd hh ha

/-- The four levels strictly between the certified roots at k = 86.
If the two seeds ever agree, each level loses separation via a short match
of the upper walk or failure of a two-block match of the lower walk. -/
theorem two_sided_alternative {m n d : ℕ} (hm : 25 ≤ m) (hd : d ≤ 3)
    (he : seq (m^2) (n-1) = seq 4 (n-1)) :
    ∃ k ≥ 86, k^2 < n ∧
      ((∀ H ≤ 2*k, Complete k (2*k-d) H) ∨ ¬ Reach k (2*k-d-1) (2*k-d+1)) := by
  let r (k : ℕ) := 2*k-d
  have sep (k : ℕ) (hk : 86 ≤ k)
      (lo : rootAt 2 k ≤ r k - 1) (up : r k ≤ rootAt m k) : k^2 < n := by
    by_contra! h
    have he' : rootAt m k = rootAt 2 k := congrArg Nat.sqrt (seq_eq_of_eq_later he
      (show n-1 ≤ k^2-1 by omega))
    unfold r at lo up
    omega
  by_contra! bad
  have all (k : ℕ) (hk : 86 ≤ k) : rootAt 2 k ≤ r k-1 ∧ r k ≤ rootAt m k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hl : rootAt 2 86 = 168 := by
        change Nat.sqrt (seq 4 (86^2-1)) = 168
        rw [Cutoffs.base86, pow_two, Nat.sqrt_eq]
      have hu : 172 ≤ rootAt m 86 := by
        have hx : seq (25^2) (86^2-1) ≤ seq (m^2) (86^2-1) :=
          seq_seed_mono _ (Nat.pow_le_pow_left hm 2)
        rw [Cutoffs.seed25_86] at hx
        have hsq := root_sq (by omega : 0 < m) (by decide : 0 < 86)
        by_contra! h
        have := Nat.pow_le_pow_left (show rootAt m 86 ≤ 171 by omega) 2
        omega
      unfold r
      omega
    | succ k hk ih =>
      have hx := bad k hk (sep k hk ih.1 ih.2)
      have hk' : 0 < k := by omega
      have heq : r (k+1) = r k+2 := by unfold r;omega
      have hr : Reach k (r k-1) (r k+1) := hx.2
      have hlow := (reach_from_walk (by decide : 0 < 2) hk').mp
        (reach_weaken ih.1 le_rfl hr)
      refine ⟨by omega,?_⟩
      by_contra! hu
      have ha := Nat.pow_le_pow_left ih.2 2
      have hb := Nat.pow_le_pow_left (show rootAt m (k+1) ≤ r k+1 by omega) 2
      rw [root_sq (by omega : 0 < m) hk'] at ha
      rw [root_sq (by omega : 0 < m) (by omega : 0 < k+1)] at hb
      have hp := packed_of_cross (by omega : 0 < m) hk' ha hb
      obtain ⟨H,hH,hn⟩ := hx.1
      exact hn (complete_of_packed hk' (by omega) hp hH)
  have ⟨hl,hu⟩ := all (86+n) (by omega)
  have hlt := sep _ (by omega) hl hu
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (86+n)
  omega

/-- A fixed level where one residue is always absent and the word always
fits across the lower two target blocks would already settle seed 25. -/
theorem seed25_obstruction {d : ℕ} (hd : d ≤ 3)
    (hb : ∀ k ≥ 86, (∃ H ≤ 2*k, ¬ Complete k (2*k-d) H) ∧
       Reach k (2*k-d-1) (2*k-d+1)) :
    (∀ m ≥ 25, ∀ n : ℕ, seq 4 (n-1) < seq (m^2) (n-1)) ∧
      ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  have sep (m : ℕ) (hm : 25 ≤ m) (n : ℕ) : seq 4 (n-1) < seq (m^2) (n-1) := by
    refine lt_of_le_of_ne (seq_seed_mono _ (Nat.pow_le_pow_left (show 2 ≤ m by omega) 2)) ?_
    intro he
    obtain ⟨k,hk,_,hp⟩ := two_sided_alternative hm hd he.symm
    obtain ⟨⟨H,hH,hc⟩,hr⟩ := hb k hk
    exact hp.elim (fun h => hc (h H hH)) (fun h => h hr)
  refine ⟨sep,?_⟩
  intro h
  obtain ⟨N,hN⟩ := h 25 (by decide)
  exact (ne_of_lt (sep 25 le_rfl (N+1))) (hN (N+1) (by omega)).symm

theorem residue_obstruction
    (hb : ∃ d > 0, ∃ K : ℕ, ∀ k ≥ K, ∃ H ≤ 2*k, ¬ Complete k (2*k+d) H) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro mainHyp
  obtain ⟨d,hd,K,h⟩ := hb
  obtain ⟨k,hk,hp⟩ := packings_unbounded mainHyp d hd (K+1)
  obtain ⟨H,hH,hn⟩ := h k (by omega)
  exact hn (complete_of_packed (by omega) (by omega) hp hH)

end OMA.S_oeis_a159629
#print axioms OMA.S_oeis_a159629.last_above
#print axioms OMA.S_oeis_a159629.covers_of_packed
#print axioms OMA.S_oeis_a159629.two_sided_alternative
#print axioms OMA.S_oeis_a159629.residue_obstruction

#print axioms OMA.S_oeis_a159629.seed25_obstruction

