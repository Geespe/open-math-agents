import OMAStatements.S_oeis_a240697

/-!
# A240697 through one million, with the exact values at all listed exceptions

The bit numbered 2n records coverage of the sum 2n. A shift intersects the
prime mask with itself to identify prime pairs. To add two pairs with the
same gap d, first discard all second starts below p+d, then shift the
remaining bits to their sum positions. Reading this construction backwards
gives the four primes with the required ordering.

A short list of starts suffices for positive assertions. For lower bounds
on the exceptional values the proof checks *all* starts. The arithmetic
equalities are reduced by the Lean kernel. No external list is trusted.
The imported conjecture is never used as a premise.
-/
namespace A240697

open OMA.S_oeis_a240697

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/oeis-a247893.R1.H1.lean#L13 (via LTS Wiki)
def geo (d n : Nat) := ((1 <<< (d * (n / d + 2))) - 1) / ((1 <<< d) - 1)

-- The trial-divisor filter follows @Eloitor's sieve_sound, as does the minFac argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/oeis-a059998.R2.H2.R1.H2.R1.H4.R1.lean#L67-L118 (via LTS Wiki)
def indices (D : ℕ) := (List.range D).filter fun i =>
  decide (i + 2 ≤ 47) || Nat.gcd (i + 2) (Nat.factorial 47) == 1

def sieve (N D : ℕ) :=
  let mask := ((1 : ℕ) <<< (N+1)) - 1
  let strike := (indices D).foldl (fun w i => w ||| (geo (i+2) N <<< (2*(i+2)))) 3
  mask ^^^ (strike &&& mask)

def pairs (P d : ℕ) := P &&& (P >>> d)

def layer (P d : ℕ) (L : List ℕ) :=
  let Q := pairs P d
  L.foldl (fun w p => w ||| (if Q.testBit p then (Q >>> (p+d)) <<< (2*(p+d)) else 0)) 0

def stamps (L : List ℕ) :=
  L.foldl (fun w p => w ||| ((1 : ℕ) <<< (2*p))) 0

def exceptions : List ℕ :=
  [1, 2, 3, 4, 6, 16, 76, 181, 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274, 314, 391, 404,
   484, 499, 604, 619, 691, 709, 859, 1054, 1129, 1399, 1469, 1559, 1574, 2729, 4006, 5804, 229, 34]

def special : List ℕ := [5, 7, 8, 9, 10, 716]

def evens (B : ℕ) := ((((1 : ℕ) <<< (2*B)) - 1) / 3) <<< 2

def certificate (B D : ℕ) (L : List ℕ) : Prop :=
  (layer (sieve (2*B) D) 6 L ||| stamps (exceptions ++ special)) &&& evens B = evens B
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/oeis-a247893.R1.H1.lean#L716-L753 (via LTS Wiki)
lemma geomBit (d k i : Nat) (hd : 0 < d) (hi : i < d*k) :
    (((2^(d*k)-1)/(2^d-1) : Nat).testBit i = true) ↔ d ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hp : 1 < 2^d := Nat.one_lt_two_pow (by omega)
    have hdiv : 2^d-1 ∣ 2^(d*k)-1 := by
      rw [pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
    have he : (2^(d*(k+1))-1)/(2^d-1) = 2^d*((2^(d*k)-1)/(2^d-1))+1 := by
      apply Nat.div_eq_of_eq_mul_left (by omega)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.div_mul_cancel hdiv, Nat.mul_add, Nat.mul_one, pow_add]
      have ht := Nat.two_pow_pos (d*k)
      have hm := Nat.mul_le_mul_left (2^d) ht
      rw [Nat.mul_sub, Nat.mul_comm (2^(d*k))]
      omega
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · rename_i h
      rw [show (1:Nat) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero d, fun h' => (Nat.eq_zero_of_dvd_of_lt h' h).symm⟩
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih _ (by omega)]
      simpa [Nat.sub_add_cancel (show d ≤ i by omega)] using
        (Nat.dvd_add_iff_left (k := d) (m := i-d) (dvd_refl d))

lemma geoBit (d n i : Nat) (hd : 0 < d) (hi : i < n+d) :
    (geo d n).testBit i = true ↔ d ∣ i := by
  unfold geo
  simp only [Nat.shiftLeft_eq, one_mul]
  apply geomBit _ _ _ hd
  rw [Nat.mul_add]
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/oeis-a059998.R2.H2.R1.H2.R1.H4.R1.lean#L54-L63 (via LTS Wiki)
lemma union_bit (L : List ℕ) (f : ℕ → ℕ) (a n : ℕ) :
    Nat.testBit (L.foldl (fun w i => w ||| f i) a) n = true ↔
      a.testBit n = true ∨ ∃ i ∈ L, (f i).testBit n = true := by
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    simp only [or_and_right, exists_or, exists_eq_left, or_assoc]



/-- This works for every ceiling N. D determines how far to sieve. -/
lemma sieve_spec {N D x : ℕ} (hD : N < (D+2)^2) (hx : x ≤ N) :
    (sieve N D).testBit x = true ↔ x.Prime := by
  let M := ((1 : ℕ) <<< (N+1)) - 1
  let f := fun i : ℕ => geo (i+2) N <<< (2*(i+2))
  let W := (indices D).foldl (fun w i => w ||| f i) 3
  have full : M.testBit x = true := by
    rw [show M = 2^(N+1)-1 by simp [M, Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have small : (3:ℕ).testBit x = true ↔ x < 2 := by
    rw [show (3:ℕ) = 2^2-1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have reduceMask : (sieve N D).testBit x = true ↔ ¬ W.testBit x = true := by
    change (M ^^^ (W &&& M)).testBit x = true ↔ _
    rw [Nat.testBit_xor, Nat.testBit_and, full]
    cases W.testBit x <;> decide
  rw [reduceMask]
  unfold W
  rw [union_bit, small]
  constructor
  · intro h
    have lower : 2 ≤ x := by omega
    by_contra hc
    let d := x.minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hs : d^2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
    have hd := hp.two_le
    have hdd : d < D+2 := by nlinarith
    have htw : 2*d ≤ x := by nlinarith
    apply h
    right
    refine ⟨d-2, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel hd, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact or_iff_not_imp_left.mpr fun hh => (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    unfold f
    rw [Nat.sub_add_cancel hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      geoBit _ _ _ (by omega) (by omega)]
    exact ⟨htw, Nat.dvd_sub (Nat.minFac_dvd _) (dvd_mul_left _ _)⟩
  · rintro hp (hl | ⟨i, _, hi⟩)
    · exact Nat.not_lt_of_le hp.two_le hl
    unfold f at hi
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      geoBit _ _ _ (by omega) (by omega)] at hi
    have dv : i+2 ∣ x := by
      rw [← Nat.sub_add_cancel hi.1]
      exact Nat.dvd_add hi.2 (dvd_mul_left _ _)
    have := (Nat.dvd_prime_two_le hp (by omega : 2 ≤ i+2)).mp dv
    omega

lemma stamps_spec (L : List ℕ) (n : ℕ) : (stamps L).testBit (2*n) = true ↔ n ∈ L := by
  unfold stamps
  rw [union_bit, Nat.zero_testBit]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨p,hp,e⟩)
    · contradiction
    · exact (show p = n by omega) ▸ hp
  · intro h
    exact Or.inr ⟨n, h, rfl⟩

lemma pair_spec {N D x d : ℕ} (hD : N < (D+2)^2) (hx : x+d ≤ N) :
    (pairs (sieve N D) d).testBit x = true ↔ x.Prime ∧ (x+d).Prime := by
  unfold pairs
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    sieve_spec hD (by omega), sieve_spec hD (by omega)]
  simp [add_comm]

lemma layer_spec {N D n d : ℕ} (hD : N < (D+2)^2) (hn : 2*n ≤ N) (L : List ℕ) :
    (layer (sieve N D) d L).testBit (2*n) = true ↔
      ∃ p ∈ L, ∃ q : ℕ, p+d ≤ q ∧ p+q+d = 2*n ∧
        p.Prime ∧ (p+d).Prime ∧ q.Prime ∧ (q+d).Prime := by
  unfold layer
  dsimp only
  rw [union_bit, Nat.zero_testBit]
  constructor
  · rintro (h | ⟨p,hl,hw⟩)
    · contradiction
    split at hw
    next hh =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at hw
      have hp := (pair_spec hD (show p+d ≤ N by omega)).mp hh
      have hq : (pairs (sieve N D) d).testBit (2*n-p-d) = true := by
        have bound := hw.1
        rw [show 2*n-p-d = p+d+(2*n-2*(p+d)) by omega]
        exact hw.2
      exact ⟨p, hl, 2*n-p-d, by omega, by omega, hp.1, hp.2,
        (pair_spec hD (by omega)).mp hq⟩
    next => simp at hw
  · rintro ⟨p,hl,q,hle,hs,hp,hpd,hq,hqd⟩
    refine Or.inr ⟨p, hl, ?_⟩
    have hh := (pair_spec hD (show p+d ≤ N by omega)).mpr ⟨hp,hpd⟩
    rw [if_pos hh, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_shiftRight]
    refine ⟨by omega, ?_⟩
    rw [show p+d+(2*n-2*(p+d)) = q by omega]
    exact (pair_spec hD (show q+d ≤ N by omega)).mpr ⟨hq,hqd⟩

lemma gap_of_layer {N D n d : ℕ} (hD : N < (D+2)^2) (hn : 2*n ≤ N) (hd : 0 < d)
    {L : List ℕ} (h : (layer (sieve N D) d L).testBit (2*n) = true) : IsGap n d := by
  obtain ⟨p, _, q, hle, hs, hp, hp', hq, hq'⟩ := (layer_spec hD hn L).mp h
  exact ⟨p, p+d, q, q+d, hp, hp', hq, hq', by omega, hle, by omega,
    by omega, by omega, by omega⟩

lemma full_layer {N D n d : ℕ} (hD : N < (D+2)^2) (hn : 2*n ≤ N) (hd : 0 < d) :
    (layer (sieve N D) d (List.range (N/2+1))).testBit (2*n) = true ↔ IsGap n d := by
  refine ⟨gap_of_layer hD hn hd, ?_⟩
  rintro ⟨p,r,q,s,hp,hr,hq,hs,hpr,hrq,hqs,h₁,h₂,he⟩
  rw [show r = p+d by omega] at hr
  rw [show s = q+d by omega] at hs
  exact (layer_spec hD hn _).mpr ⟨p,List.mem_range.mpr (by omega),q,by omega,by omega,hp,hr,hq,hs⟩

end A240697





namespace A240697
open OMA.S_oeis_a240697

lemma even_gap {n d : ℕ} (h : IsGap n d) : 0 < d ∧ d % 2 = 0 := by
  obtain ⟨p,r,q,s,hp,hr,_,hs,hpr,_,hqs,h₁,_,he⟩ := h
  have h1 := hp.eq_two_or_odd
  have h2 := hr.eq_two_or_odd
  have h4 := hs.eq_two_or_odd
  have := hp.two_le
  omega

lemma good_of_short {n d : ℕ} (hd : d ≤ 6) (h : IsGap n d) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  have hu : a n ≤ d := Nat.sInf_le (s := {k : ℕ | IsGap n k}) h
  have hm : IsGap n (a n) := Nat.sInf_mem (s := {k : ℕ | IsGap n k}) ⟨d,h⟩
  have := even_gap hm
  omega

lemma exceptions_spec (n : ℕ) : n ∈ exceptions ↔ n ∈ listed := by
  simp only [exceptions, listed, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/reductions/oeis-a240697.R1.lean#L32-L42 (via LTS Wiki)
set_option maxRecDepth 10000 in
private theorem exceptional_gaps {n : ℕ} (hn : n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ)) :
    ∃ d ≤ 6, IsGap n d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, 3, 5, 5, 7, by decide⟩
  · exact ⟨4, by decide, 3, 7, 7, 11, by decide⟩
  · exact ⟨2, by decide, 3, 5, 11, 13, by decide⟩
  · exact ⟨2, by decide, 5, 7, 11, 13, by decide⟩
  · exact ⟨4, by decide, 3, 7, 13, 17, by decide⟩
  · exact ⟨2, by decide, 3, 5, 1427, 1429, by decide⟩

lemma cert_sound {B D : ℕ} (hD : 2*B < (D+2)^2) {L : List ℕ}
    (cert : certificate B D L) (n : ℕ) (hn : 1 ≤ n) (hu : n ∉ listed) (hb : n ≤ B) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  by_cases h : n ∈ ({5,7,8,9,10,716} : Finset ℕ)
  · obtain ⟨d, hd, hg⟩ := exceptional_gaps h
    exact good_of_short hd hg
  have miss : n ∉ exceptions ++ special := by
    rw [List.mem_append, exceptions_spec]
    simp only [special, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact not_or.mpr ⟨hu,h⟩
  have bit : (evens B).testBit (2*n) = true := by
    unfold evens
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [Nat.shiftLeft_eq, one_mul, show (3:ℕ) = 2^2-1 by rfl,
        geomBit 2 B _ (by decide) (by omega)]
    omega
  unfold certificate at cert
  have hh := congrArg (fun w : ℕ => w.testBit (2*n)) cert
  rw [Nat.testBit_and, bit, Bool.and_true, Nat.testBit_or, Bool.or_eq_true, stamps_spec] at hh
  exact good_of_short (by decide : 6 ≤ 6) (gap_of_layer hD (by omega : 2*n ≤ 2*B)
    (by decide : 0 < 6) (hh.resolve_right miss))

def allStarts (B D d : ℕ) := layer (sieve (2*B) D) d (List.range (B+1))

def through (B D k : ℕ) :=
  (List.range k).foldl (fun w j => w ||| allStarts B D (2*(j+1))) 0

lemma allStarts_spec {B D n d : ℕ} (hD : 2*B < (D+2)^2) (hb : n ≤ B) (hd : 0 < d) :
    (allStarts B D d).testBit (2*n) = true ↔ IsGap n d := by
  simpa only [allStarts, show 2*B/2 = B by omega] using
    (full_layer hD (show 2*n ≤ 2*B by omega) hd)

lemma through_spec {B D n : ℕ} (hD : 2*B < (D+2)^2) (hb : n ≤ B) (k : ℕ) :
    (through B D k).testBit (2*n) = true ↔ ∃ d ≤ 2*k, IsGap n d := by
  unfold through
  rw [union_bit, Nat.zero_testBit]
  constructor
  · rintro (h | ⟨j,hj,hw⟩)
    · contradiction
    have := List.mem_range.mp hj
    exact ⟨2*(j+1), by omega, (allStarts_spec hD hb (by omega : 0 < 2*(j+1))).mp hw⟩
  · rintro ⟨d, hd, hg⟩
    obtain ⟨hpos, he⟩ := even_gap hg
    refine Or.inr ⟨d/2-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show 2*(d/2-1+1) = d by omega]
    exact (allStarts_spec hD hb hpos).mpr hg

theorem exact_group (B D k : ℕ) (L : List ℕ) (hD : 2*B < (D+2)^2)
    (hb : ∀ n ∈ L, n ≤ B) (hk : 0 < k)
    (lo : through B D (k-1) &&& stamps L = 0)
    (hi : allStarts B D (2*k) &&& stamps L = stamps L) :
    ∀ n ∈ L, a n = 2*k := by
  intro n hn
  have mark := (stamps_spec L n).mpr hn
  have hl := congrArg (fun w : ℕ => w.testBit (2*n)) lo
  have hh := congrArg (fun w : ℕ => w.testBit (2*n)) hi
  rw [Nat.testBit_and, mark, Bool.and_true, Nat.zero_testBit] at hl
  rw [Nat.testBit_and, mark, Bool.and_true] at hh
  have hg := (allStarts_spec hD (hb n hn) (by omega : 0 < 2*k)).mp hh
  have ha : a n ≤ 2*k := Nat.sInf_le (s := {d : ℕ | IsGap n d}) hg
  have hm : IsGap n (a n) := Nat.sInf_mem (s := {d : ℕ | IsGap n d}) ⟨2*k,hg⟩
  have := even_gap hm
  by_contra he
  have ht := (through_spec hD (hb n hn) (k-1)).mpr ⟨a n, by omega, hm⟩
  simp [hl] at ht


def zeros : List ℕ := [1,2,3,4,6]
def tens : List ℕ := [16,76,181]
def twelves : List ℕ :=
  [19,31,44,64,79,86,124,139,259,269,274,314,391,404,484,499,604,619,691,709,859,1054,1129,
   1399,1469,1559,1574,2729,4006,5804]

theorem zeros_exact (n : ℕ) (h : n ∈ zeros) : a n = 0 := by
  have hb : n ≤ 6 := (by decide : ∀ i ∈ zeros, i ≤ 6) n h
  have check : through 6 2 6 &&& stamps zeros = 0 := by decide +kernel
  have bs := congrArg (fun w : ℕ => w.testBit (2*n)) check
  rw [Nat.testBit_and, (stamps_spec _ _).mpr h, Bool.and_true, Nat.zero_testBit] at bs
  have he : {d : ℕ | IsGap n d} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro d hg
    have bd : d ≤ 2*6 := by
      obtain ⟨p,r,q,s,_,_,_,_,_,_,_,_,hs,hd⟩ := (show IsGap n d from hg)
      omega
    have hbit := (through_spec (by decide : 2*6 < (2+2)^2) hb 6).mpr ⟨d,bd,hg⟩
    simp [bs] at hbit
  rw [a, he, Nat.sInf_empty]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tens_exact : ∀ n ∈ tens, a n = 10 :=
  exact_group 181 18 5 tens (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem twelves_exact : ∀ n ∈ twelves, a n = 12 :=
  exact_group 5804 106 6 twelves (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eighteen : a 229 = 18 :=
  exact_group 229 20 9 [229] (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) 229 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem twenty_four : a 34 = 24 :=
  exact_group 34 7 12 [34] (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) 34 (by decide)

lemma outside (n : ℕ) (hn : n ∈ listed) :
    ¬ (a n = 2 ∨ a n = 4 ∨ a n = 6) := by
  have parts : ∀ i ∈ exceptions,
      i ∈ zeros ∨ i ∈ tens ∨ i ∈ twelves ∨ i = 229 ∨ i = 34 := by decide +kernel
  rcases parts n ((exceptions_spec n).mpr hn) with h|h|h|rfl|rfl
  · rw [zeros_exact n h]; decide
  · rw [tens_exact n h]; decide
  · rw [twelves_exact n h]; decide
  · rw [eighteen]; decide
  · rw [twenty_four]; decide
def starts : List ℕ :=
  [5, 7, 11, 13, 17, 23, 31, 37, 41, 47, 53, 61, 67, 73, 83, 97, 101, 103, 107, 131, 151,
    157, 167, 173, 191, 193, 223, 227, 233, 251, 257, 263, 271, 277, 307, 311, 331, 347,
    353, 367, 373, 383, 433, 443, 457, 461, 503, 541, 557, 563, 571, 587, 593, 601, 607,
    613, 641, 647, 653, 677, 727, 733, 751, 821, 823, 853, 857, 877, 881, 941, 947, 971,
    977, 991, 1013, 1033, 1063, 1087, 1091, 1097, 1103, 1117, 1123, 1181, 1187, 1217, 1223,
    1231, 1277, 1283, 1291, 1297, 1301, 1321, 1361, 1367, 1423, 1427, 1433, 1447, 1453,
    1481, 1483, 1487, 1493, 1543, 1553, 1601, 1607, 1613, 1621, 1657, 1663, 1693, 1741,
    1747, 1753, 1777, 1783, 1861, 1867, 1871, 1873, 1901, 1907, 1973, 1987, 1993, 1997,
    2011, 2063, 2081, 2083, 2131, 2137, 2207, 2237, 2267, 2281, 2287, 2333, 2341, 2351,
    2371, 2377, 2383, 2393, 2411, 2417, 2441, 2467, 2543, 2551, 2657, 2671, 2677, 2683,
    2687, 2693, 2707, 2713, 2791, 2797, 2837, 2851, 2897, 2903, 2957, 2963, 3061, 3083,
    3163, 3181, 3203, 3251, 3253, 3301, 3307, 3313, 3323, 3407, 3457, 3461, 3463, 3511,
    3527, 3533, 3541, 3607, 3617, 3631, 3637, 3671, 3691, 3727, 3733, 3761, 3797, 3847,
    3911, 3917, 3923, 4001, 4007, 4013, 4021, 4051, 4073, 4093, 4127, 4133, 4153, 4211,
    4253, 4283, 4357, 4391, 4441, 4451, 4457, 4507, 4513, 4517, 4561, 4591, 4597, 4637,
    4643, 4651, 4657, 4673, 4723, 4783, 4787, 4793, 4871, 4903, 4931, 4937, 4951, 4967,
    4987, 4993, 5003, 5081, 5101, 5107, 5113, 5147, 5227, 5231, 5273, 5297, 5303, 5381,
    5387, 5393, 5407, 5413, 5431, 5437, 5443, 5471, 5477, 5501, 5521, 5557, 5563, 5641,
    5647, 5651, 5653, 5683, 5711, 5737, 5743, 5801, 5807, 5821, 5843, 5851, 5861, 5897,
    5981, 6037, 6047, 6067, 6073, 6197, 6211, 6257, 6263, 6271, 6311, 6317, 6323, 6337,
    6353, 6361, 6367, 6373, 6421, 6547, 6563, 6571, 6653, 6673, 6703, 6823, 6827, 6857,
    6863, 6911, 6961, 6971, 6977, 6991, 7013, 7103, 7121, 7187, 7207, 7213, 7237, 7247,
    7411, 7451, 7481, 7517, 7523, 7541, 7577, 7583, 7643, 7681, 7717, 7753, 7817, 7823,
    7867, 7873, 7877, 7901, 7927, 8011, 8053, 8081, 8087, 8111, 8117, 8161, 8231, 8237,
    8263, 8287, 8291, 8311, 8363, 8423, 8461, 8521, 8537, 8623, 8641, 8663, 8693, 8707,
    8713, 8731, 8741, 8831, 8861, 8887, 8923, 8963, 9001, 9007, 9043, 9103, 9127, 9151,
    9181, 9203, 9221, 9277, 9337, 9343, 9371, 9391, 9397, 9413, 9431, 9433, 9461, 9473,
    9491, 9533, 9613, 9623, 9643, 9733, 9743, 9781, 9811, 9833, 9851, 9901, 9923, 9967,
    10061, 10093, 10133, 10163, 10253, 10267, 10331, 10337, 10453, 10457, 10601, 10607,
    10651, 10657, 10723, 10733, 10831, 10853, 10861, 10883, 10903, 10973, 10987, 11087,
    11113, 11171, 11251, 11273, 11311, 11393, 11483, 11491, 11497, 11587, 11777, 11783,
    11801, 11821, 11827, 11833, 11903, 11933, 11953, 11981, 12037, 12043, 12101, 12113,
    12143, 12157, 12263, 12323, 12373, 12451, 12473, 12491, 12511, 12541, 12547, 12577,
    12583, 12613, 12641, 12653, 12757, 12823, 12893, 12911, 12953, 12973, 13001, 13003,
    13037, 13043, 13093, 13103, 13121, 13171, 13291, 13331, 13411, 13451, 13463, 13591,
    13613, 13681, 13687, 13691, 13723, 13751, 13873, 13901, 14051, 14081, 14143, 14153,
    14243, 14321, 14341, 14401, 14431, 14543, 14551, 14621, 14633, 14731, 14741, 14753,
    14821, 14891, 14923, 14951, 15101, 15131, 15193, 15263, 15271, 15313, 15461, 15601,
    15641, 15643, 15661, 15731, 15733, 15761, 15791, 15803, 15881, 15901, 15913, 16001,
    16061, 16063, 16091, 16183, 16223, 16333, 16363, 16411, 16421, 16481, 16561, 16651,
    16693, 16741, 16823, 16883, 16921, 16931, 16981, 17021, 17041, 17093, 17183, 17203,
    17293, 17321, 17383, 17443, 17471, 17483, 17491, 17573, 17707, 17783, 17903, 17923,
    17971, 17981, 18041, 18043, 18121, 18143, 18211, 18223, 18251, 18301, 18433, 18451,
    18713, 18743, 18911, 18913, 18973, 19031, 19073, 19081, 19213, 19231, 19373, 19381,
    19421, 19423, 19441, 19463, 19471, 19483, 19501, 19553, 19603, 19681, 19753, 19813,
    19861, 19973, 20023, 20101, 20123, 20143, 20341, 20353, 20593, 20743, 20873, 21011,
    21013, 21061, 21163, 21341, 21391, 21401, 21481, 21493, 21563, 21611, 21751, 21991,
    22123, 22153, 22271, 22273, 22391, 22441, 22543, 22613, 22853, 22871, 23081, 23203,
    23291, 23321, 23603, 23623, 23671, 23893, 23911, 23971, 24001, 24043, 24091, 24103,
    24691, 24793, 25111, 25303, 25463, 25741, 25841, 25913, 26393, 26431, 26641, 26681,
    26693, 26953, 27253, 27271, 27481, 27691, 27793, 27961, 28723, 28921, 29021, 30113,
    30253, 30631, 30853, 31013, 31231, 31321, 31793, 32531, 33931, 37951, 39041, 47623]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem finite_target (n : ℕ) (hn : 1 ≤ n) (hu : n ∉ listed) (hb : n ≤ 1000000) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 :=
  cert_sound (B := 1000000) (D := 1413) (L := starts) (by decide)
    (by unfold certificate; decide +kernel) n hn hu hb

theorem exact_classification (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 1000000) :
    (a n = 2 ∨ a n = 4 ∨ a n = 6) ↔ n ∉ listed := by
  exact ⟨fun h hu => outside n hu h, fun hu => finite_target n hn hu hb⟩

end A240697

#print axioms A240697.sieve_spec
#print axioms A240697.through_spec
#print axioms A240697.finite_target
#print axioms A240697.exact_classification
#print axioms A240697.twelves_exact
