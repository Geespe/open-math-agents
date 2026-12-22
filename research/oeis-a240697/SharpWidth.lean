import A240697Verified

/-!
# Sharp width of the finite A240697 search

For a fixed even sum m and a bound B, sieve both x and m-x, indexing
both sieves by x. An excluded residue for m-x is m mod d. The one-sided
correctness proof below needs only that no prime complement can be struck.
The argument therefore works even with an incomplete list of divisors.
-/
namespace A240697
open OMA.S_oeis_a240697

def strikeBack (m B : ℕ) (L : List ℕ) :=
  L.foldl (fun w i => w ||| (geo (i+2) B <<< (m % (i+2)))) 0

/-- 600 trial offsets suffice on the small side of both applications. -/
def partitions (m B D : ℕ) (L : List ℕ) :=
  let P := sieve B (min D 600)
  P ^^^ (P &&& strikeBack m B L)

lemma keep_prime {m B D x y : ℕ} {L : List ℕ} (hL : ∀ i ∈ L, i < D) (hs : x+y = m) (hx : x ≤ B)
    (hD : B < (min D 600+2)^2) (hy : D+2 ≤ y) (hp : x.Prime) (hq : y.Prime) :
    (partitions m B D L).testBit x = true := by
  have clear : (strikeBack m B L).testBit x ≠ true := by
    unfold Ne strikeBack
    rw [union_bit, Nat.zero_testBit]
    rintro (h | ⟨i,hi,hit⟩)
    · contradiction
    have hi' := hL i hi
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      geoBit _ _ _ (by omega) (by omega)] at hit
    have hm : i+2 ∣ m - m%(i+2) := by
      have := Nat.mod_add_div m (i+2)
      exact ⟨m/(i+2), by omega⟩
    have hv : i+2 ∣ y := by
      have hd := Nat.dvd_sub hm hit.2
      rwa [show m - m%(i+2) - (x - m%(i+2)) = y by omega] at hd
    have := (Nat.dvd_prime_two_le hq (by omega : 2 ≤ i+2)).mp hv
    omega
  unfold partitions
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, (sieve_spec hD hx).mpr hp,
      Bool.eq_false_iff.mpr clear]
  rfl

def shortStarts (P : ℕ) := pairs P 2 ||| pairs P 4 ||| pairs P 6

lemma short_bit {P x d : ℕ} (hd : d = 2 ∨ d = 4 ∨ d = 6)
    (hx : P.testBit x = true) (hy : P.testBit (x+d) = true) :
    (shortStarts P).testBit x = true := by
  have h : (pairs P d).testBit x = true := by
    rw [pairs, Nat.testBit_and, Nat.testBit_shiftRight, add_comm d x, hx, hy]
    rfl
  unfold shortStarts
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  rcases hd with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A short witness with its first prime bounded by W. -/
def BoundedStart (n W : ℕ) : Prop :=
  ∃ p r q s : ℕ, p ≤ W ∧ p.Prime ∧ r.Prime ∧ q.Prime ∧ s.Prime ∧
    p < r ∧ r ≤ q ∧ q < s ∧ p+s = 2*n ∧ r+q = 2*n ∧ r-p ≤ 6

lemma no_smaller {n W D : ℕ} {L : List ℕ} (hL : ∀ i ∈ L, i < D) (hD : W+6 < (min D 600+2)^2) (hn : W+6+(D+2) ≤ 2*n)
    (check : shortStarts (partitions (2*n) (W+6) D L) &&& ((1 <<< (W+1)) - 1) = 0) :
    ¬ BoundedStart n W := by
  rintro ⟨p,r,q,s,hw,hp,hr,hq,hs,hpr,hrq,hqs,he,he',hd⟩
  have hg : IsGap n (r-p) := ⟨p,r,q,s,hp,hr,hq,hs,hpr,hrq,hqs,he,he',rfl⟩
  obtain ⟨_,_⟩ := even_gap hg
  have h1 := keep_prime hL he (by omega : p ≤ W+6) hD (by omega) hp hs
  have h2 := keep_prime hL he' (by omega : r ≤ W+6) hD (by omega) hr hq
  have hh := short_bit (by omega : r-p = 2 ∨ r-p = 4 ∨ r-p = 6) h1
    (by rwa [show p + (r-p) = r by omega])
  have hh' := congrArg (fun w : ℕ => w.testBit p) check
  rw [Nat.testBit_and, hh, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show p < W+1 by omega), Nat.zero_testBit] at hh'
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem forced_start : ¬ BoundedStart 645706 47622 :=
  no_smaller (D := 1135) (L := indices 1135)
    (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1) (by decide) (by decide) (by decide +kernel)

lemma cert_width {B D W : ℕ} (hD : 2*B < (D+2)^2) {L : List ℕ}
    (cert : certificate B D L) (bound : ∀ p ∈ L, p ≤ W) (hw : 5 ≤ W)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ∉ listed) (hb : n ≤ B) : BoundedStart n W := by
  by_cases h : n ∈ ({5,7,8,9,10,716} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 5, 5, 7, by omega, by decide⟩
    · exact ⟨3, 7, 7, 11, by omega, by decide⟩
    · exact ⟨3, 5, 11, 13, by omega, by decide⟩
    · exact ⟨5, 7, 11, 13, by omega, by decide⟩
    · exact ⟨3, 7, 13, 17, by omega, by decide⟩
    · exact ⟨3, 5, 1427, 1429, by omega, by decide +kernel⟩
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
  obtain ⟨p,hl,q,hle,hs,hp,hp',hq,hq'⟩ :=
    (layer_spec (d := 6) hD (by omega : 2*n ≤ 2*B) L).mp (hh.resolve_right miss)
  exact ⟨p,p+6,q,q+6,bound p hl,hp,hp',hq,hq',by omega,hle,by omega,
    by omega,by omega,by omega⟩

def CoversMillion (W : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ listed → n ≤ 1000000 → BoundedStart n W

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem sharp_width : IsLeast {W | CoversMillion W} 47623 := by
  constructor
  · exact cert_width (B := 1000000) (D := 1413) (L := starts) (by decide)
      (by unfold certificate; decide +kernel) (by decide +kernel) (by decide)
  · intro W hW
    change CoversMillion W at hW
    obtain ⟨p,r,q,s,hp,h⟩ := hW 645706 (by decide) (by decide +kernel) (by decide)
    by_contra! hlt
    exact forced_start ⟨p,r,q,s,by omega,h⟩

/-- Divisors stored as d-2, as in indices. They need not be prime or exhaustive. -/
def divisorsLarge : List ℕ :=
  [1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95,
    99, 101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165, 171, 177, 179, 189,
    197, 209, 237, 239, 249, 255, 279, 281, 345, 347, 387, 399, 407, 431, 437, 441, 461, 485,
    561, 567, 599, 615, 617, 785, 807, 827, 851, 855, 885, 969, 995, 1047, 1049, 1059, 1179,
    1191, 1277, 1295, 1359, 1449, 1481, 1491, 1569, 1611, 1691, 1745, 1781, 1859, 1899, 2015,
    2279, 2727, 2855, 3047, 3605, 3699, 3731, 3765, 3861, 3875, 3917, 3999, 4601, 5057, 6371,
    6671, 9011, 10077, 10319, 10341, 11481, 17019, 20105, 21317, 23319, 24969, 25931, 28619,
    31389, 42699, 44201, 49631, 54719, 63329, 72495, 89429, 100101]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem large_lower : ¬ BoundedStart 5288905169 328060 :=
  no_smaller (D := 100102) (L := divisorsLarge)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- The product of 2^k consecutive naturals, with logarithmic recursion depth. -/
def intervalProduct : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => intervalProduct k a * intervalProduct k (a+2^k)

lemma interval_dvd (k a d : ℕ) (hl : a ≤ d) (hu : d < a+2^k) :
    d ∣ intervalProduct k a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hu
    simp only [intervalProduct, show a = d by omega]
    exact dvd_refl _
  | succ k ih =>
    rw [intervalProduct]
    rw [pow_succ] at hu
    by_cases h : d < a+2^k
    · exact dvd_mul_of_dvd_left (ih a hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

lemma prime_check {n k : ℕ} (hn : 2 ≤ n) (hb : n < (2^k + 1)^2)
    (hg : Nat.gcd n (intervalProduct k 1) = 1) : n.Prime := by
  by_contra hc
  have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := hp.two_le
  have hu : n.minFac < 1 + 2^k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (by omega : 2^k+1 ≤ n.minFac) 2
    exact (not_lt_of_ge (hsq.trans hh)) hb
  have h := Nat.dvd_gcd (Nat.minFac_dvd n) (interval_dvd k 1 _ (by omega) hu)
  rw [hg, Nat.dvd_one] at h
  omega

set_option maxHeartbeats 32000000 in
theorem large_exact : IsLeast {W | BoundedStart 5288905169 W} 328061 := by
  constructor
  · refine ⟨328061,328067,10577482271,10577482277,by decide,?_,?_,?_,?_,by decide⟩
    · exact prime_check (k := 10) (by decide) (by decide) (by decide +kernel)
    · exact prime_check (k := 10) (by decide) (by decide) (by decide +kernel)
    · exact prime_check (k := 17) (by decide) (by decide) (by decide +kernel)
    · exact prime_check (k := 17) (by decide) (by decide) (by decide +kernel)
  · rintro W ⟨p,r,q,s,hp,h⟩
    by_contra! hlt
    exact large_lower ⟨p,r,q,s,by omega,h⟩

#print axioms forced_start
#print axioms sharp_width
#print axioms large_lower
#print axioms large_exact
end A240697
