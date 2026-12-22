import OMAStatements.S_oeis_a066023
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace A066023Mixed

/-- The residues -(-n)^i exhaust the admissible labels at a primitive prime. -/
def label (n p i : ℕ) := (-((-(n : ZMod p)) ^ i)).val

theorem has_label {n m p : ℕ} (hp : p.Prime) (hn : p ∣ n^7+1)
    (hm : p ∣ m^7+1) (hprim : -(n : ZMod p) ≠ 1) :
    ∃ i : Fin 7, m ≡ label n p i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have pow_one (v : ℕ) (hv : p ∣ v^7+1) : (-(v : ZMod p))^7=1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hv
    push_cast at hz
    linear_combination -hz
  have hroot : IsPrimitiveRoot (-(n : ZMod p)) 7 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (pow_one n hn) hprim)
  obtain ⟨i,hi,he⟩ := hroot.eq_pow_of_pow_eq_one (pow_one m hm)
  have hh : (m : ZMod p) = -((-(n : ZMod p))^i) := by rw [he, neg_neg]
  refine ⟨⟨i,hi⟩, ?_⟩
  change m % p = _ % p
  rw [← ZMod.val_natCast p m, hh]
  exact (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm

/-- Exact finite certificate: two primitive prime moduli suffice when their
product covers the interval and every representative above n is at least n³. -/
theorem exclude_by_crt {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hnp : p ∣ n^7+1) (hnq : q ∣ n^7+1) (hpq : p.Coprime q)
    (ha : -(n : ZMod p) ≠ 1) (hb : -(n : ZMod q) ≠ 1) (hbound : n^3 ≤ p*q)
    (test : ∀ i j : Fin 7,
      let k : ℕ := Nat.chineseRemainder hpq (label n p i) (label n q j)
      n < k → n^3 ≤ k) :
    ∀ m : ℕ, n < m → m < n^3 → ¬ (n^7+1 ∣ m^7+1) := by
  intro m hl hu hd
  obtain ⟨i,hi⟩ := has_label hp hnp (hnp.trans hd) ha
  obtain ⟨j,hj⟩ := has_label hq hnq (hnq.trans hd) hb
  have hcrt := Nat.chineseRemainder_modEq_unique hpq hi hj
  have he := hcrt.eq_of_lt_of_lt (hu.trans_le hbound)
    (Nat.chineseRemainder_lt_mul hpq _ _ hp.ne_zero hq.ne_zero)
  exact (not_lt_of_ge (test i j (he ▸ hl))) (he ▸ hu)

private theorem binpow (k n a : ℕ) :
    ((a : ZMod (n+1)) ^ k) = npowBinRecAuto k (a : ZMod (n+1)) := by
  change npowRecAuto k (a : ZMod (n+1)) = _
  rw [npowRec_eq_npowBinRec]

private theorem lucas_factors {p a : ℕ} (L : List ℕ)
    (hL : L.prod = p-1) (hP : ∀ r ∈ L, r.Prime)
    (hx : (a : ZMod p)^(p-1) = 1)
    (hs : ∀ r ∈ L, (a : ZMod p)^((p-1)/r) ≠ 1) : p.Prime := by
  apply lucas_primality p a hx
  intro r hr hd
  rw [← hL] at hd
  obtain ⟨y,hy,hdvd⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hr)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hr (hP y hy)).mp hdvd
  exact hs r (he ▸ hy)

private theorem prime_102121 : Nat.Prime 102121 := by
  apply lucas_factors (a := 7) [2,2,2,3,5,23,37] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | norm_num
  · rw [binpow (n := 102120)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [binpow (n := 102120)]
    all_goals decide +kernel

private theorem prime_162709 : Nat.Prime 162709 := by
  apply lucas_factors (a := 2) [2,2,3,7,13,149] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | norm_num
  · rw [binpow (n := 162708)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [binpow (n := 162708)]
    all_goals decide +kernel

private theorem prime_16596319 : Nat.Prime 16596319 := by
  apply lucas_factors (a := 6) [2,3,17,162709] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    all_goals first | exact prime_162709 | norm_num
  · rw [binpow (n := 16596318)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    all_goals rw [binpow (n := 16596318)]
    all_goals decide +kernel

private theorem prime_165963191 : Nat.Prime 165963191 := by
  apply lucas_factors (a := 7) [2,5,16596319] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    all_goals first | exact prime_16596319 | norm_num
  · rw [binpow (n := 165963190)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    all_goals rw [binpow (n := 165963190)]
    all_goals decide +kernel

private theorem prime_5008745205680497 : Nat.Prime 5008745205680497 := by
  apply lucas_factors (a := 5) [2,2,2,2,3,7,89821,165963191] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_165963191 | norm_num
  · rw [binpow (n := 5008745205680496)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [binpow (n := 5008745205680496)]
    all_goals decide +kernel

private theorem prime_28547373318029497 : Nat.Prime 28547373318029497 := by
  apply lucas_factors (a := 5) [2,2,2,3,3,7,23,31,43,79,229,102121] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_102121 | norm_num
  · rw [binpow (n := 28547373318029496)]
    decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [binpow (n := 28547373318029496)]
    all_goals decide +kernel

set_option maxRecDepth 4096 in
theorem no_interior_169112377 :
    ∀ m : ℕ, 169112377 < m → m < 169112377^3 → ¬ (169112377^7+1 ∣ m^7+1) := by
  apply exclude_by_crt prime_5008745205680497 prime_28547373318029497 (hpq := by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 4096 in
/-- The conjectured value at the mixed base 169112377. -/
theorem value_169112377 : OMA.S_oeis_a066023.a 169112377 = 169112377^3 := by
  let n : ℕ := 169112377
  let S := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}
  have hc : n^3 ∈ S := ⟨n^7*(n^7-1)+1, by decide +kernel, by decide +kernel⟩
  change sInf S = n^3
  refine le_antisymm (Nat.sInf_le hc) (le_csInf ⟨n^3,hc⟩ ?_)
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  by_contra! hu
  have hl : n < m := by
    by_contra! hn
    have h1 := Nat.pow_le_pow_left hn 7
    have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
    omega
  exact no_interior_169112377 m hl hu ⟨k, he.trans (Nat.mul_comm _ _)⟩

end A066023Mixed
