import OMAStatements.S_oeis_a177356
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A lower bound on the time needed for distinct checkpoint states to meet. -/
namespace CheckpointDelay

open OMA.S_oeis_a177356

/-- Exact integer bound; equivalently, j! times the sum of c^k/k! for k<j. -/
def bound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (j+1) * (bound c j + c^j)

private theorem small_valuation {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : padicValRat p x < padicValRat p y) :
    x+y ≠ 0 ∧ padicValRat p (x+y) = padicValRat p x := by
  have hn : x+y ≠ 0 := by
    intro hh
    have hx' := eq_neg_of_add_eq_zero_left hh
    rw [hx', padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx hy h⟩

/-- The integral correction at stage j cannot cancel the normalized initial
    checkpoint difference. -/
theorem no_cancellation {c d : ℕ} (hd : 0 < d) (hlt : d < c)
    (A K : ℕ → ℤ) (h0 : A 0 = d)
    (hrec : ∀ j, A (j+1) = -((j+1 : ℕ) : ℤ)*A j + (c : ℤ)^(j+1)*K j)
    (j : ℕ) : A j ≠ 0 := by
  obtain ⟨p,hp⟩ := Nat.exists_factorization_lt_of_lt hd.ne' hlt
  have hprime : p.Prime := by
    by_contra hh
    simp [Nat.factorization_eq_zero_of_not_prime _ hh] at hp
  let _ : Fact p.Prime := ⟨hprime⟩
  rw [Nat.factorization_def _ hprime, Nat.factorization_def _ hprime] at hp
  have hc : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  suffices ∀ j, (A j : ℚ) ≠ 0 ∧ padicValRat p (A j : ℚ) =
      (padicValNat p d : ℤ) + padicValNat p (j.factorial) by
    exact_mod_cast (this j).1
  intro i
  induction i with
  | zero => simp [h0, hd.ne']
  | succ i ih =>
    let x : ℚ := -((i : ℚ)+1)*(A i : ℚ)
    let y : ℚ := (c : ℚ)^(i+1)*(K i : ℚ)
    have hs : (A (i+1) : ℚ) = x+y := by rw [hrec]; push_cast; rfl
    have hi : ((i : ℚ)+1) ≠ 0 := by positivity
    have hx : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hi) ih.1
    have hv : padicValRat p x = (padicValNat p d : ℤ) + padicValNat p (i+1).factorial := by
      dsimp only [x]
      rw [padicValRat.mul (neg_ne_zero.mpr hi) ih.1, padicValRat.neg,
        ← Nat.cast_add_one, padicValRat.of_nat, ih.2,
        Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i)]
      push_cast
      ring
    rw [hs]
    by_cases hy : K i = 0
    · simpa [y,hy] using And.intro hx hv
    have hy' : (K i : ℚ) ≠ 0 := by exact_mod_cast hy
    have hvy : padicValRat p y = (i+1 : ℕ)*(padicValNat p c : ℤ) + padicValInt p (K i) := by
      dsimp only [y]
      rw [padicValRat.mul (pow_ne_zero _ hc) hy', padicValRat.pow,
        padicValRat.of_nat, padicValRat.of_int]
    have hsmall : padicValNat p (i+1).factorial ≤ i :=
      Nat.le_of_lt_succ (padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero i))
    have h₁ : (1 : ℤ) ≤ padicValNat p c := by omega
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℤ) ≤ i)
    have hl : (padicValNat p d : ℤ) + padicValNat p (i+1).factorial <
        (padicValNat p c : ℤ) + i := by omega
    have hxy : padicValRat p x < padicValRat p y := by
      rw [hv,hvy,Nat.cast_add_one]
      have hnonneg : (0 : ℤ) ≤ padicValInt p (K i) := by positivity
      nlinarith only [hl,h₂,hnonneg]
    obtain ⟨hn,hv'⟩ := small_valuation hx (mul_ne_zero (pow_ne_zero _ hc) hy') hxy
    exact ⟨hn,hv'.trans hv⟩

/-- At each checkpoint the orbit values are genuine normalized residues,
including at the initial level. -/
private theorem state_lt (b c r j : ℕ) (hb : 0 < b) (hr : r < c) :
    rumorSeq b (c*b) (b*r) j < c*b+j := by
  cases j with
  | zero =>
    simpa [rumorSeq, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hr hb
  | succ j =>
    rw [rumorSeq, show j+1+c*b = c*b+(j+1) by omega]
    exact Nat.mod_lt _ (by omega)

private theorem quotient_identity (b c r j : ℕ) :
    (rumorSeq b (c*b) (b*r) (j+1) : ℤ) =
      (b : ℤ)*(rumorSeq b (c*b) (b*r) j : ℤ) -
      ((c : ℤ)*b+j+1)*
        (((b*rumorSeq b (c*b) (b*r) j)/(j+1+c*b) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (b*rumorSeq b (c*b) (b*r) j) (j+1+c*b)
  zify at h
  rw [rumorSeq]
  push_cast at h ⊢
  linear_combination h

private theorem error_estimate {b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (A X : ℕ → ℤ) (K : ℕ → ℕ)
    (hK0 : K 0 = 0)
    (hK : ∀ j, (K (j+1) : ℤ) = ((j : ℤ)+1)*((K j : ℤ)+c^j))
    (hX : ∀ j, |X j| ≤ c*b+j)
    (hE0 : c*b*A 0 - c*X 0 = 0)
    (hE : ∀ j, (c*b+j+1)*A (j+1) - c^(j+2)*X (j+1) =
      -((j : ℤ)+1)*((c*b+j)*A j - c^(j+1)*X j + A j)) :
    ∀ j, b*|(c*b+j)*A j - c^(j+1)*X j| ≤ (c*b+j)*(K j : ℤ) := by
  let M (j : ℕ) : ℤ := c*b+j
  let E (j : ℕ) : ℤ := M j*A j - c^(j+1)*X j
  have hM (j : ℕ) : 0 < M j := by dsimp [M]; positivity
  change ∀ j, b*|E j| ≤ M j*(K j : ℤ)
  intro j
  induction j with
  | zero =>
    have hz : E 0 = 0 := by simpa [E,M] using hE0
    simp [hz,hK0]
  | succ j ih =>
    have hcj : 0 ≤ c^(j+1) := by positivity
    have heq : M j*A j = E j + c^(j+1)*X j := by dsimp [E]; ring
    have hsum : M j*|A j| ≤ |E j| + c^(j+1)*|X j| := by
      calc
        _ = |M j*A j| := by rw [abs_mul, abs_of_pos (hM j)]
        _ = |E j + c^(j+1)*X j| := by rw [heq]
        _ ≤ |E j| + c^(j+1)*|X j| := by
          simpa only [abs_mul, abs_of_nonneg hcj] using abs_add_le (E j) (c^(j+1)*X j)
    have hleft := mul_le_mul_of_nonneg_left hsum hb.le
    have hright := mul_le_mul_of_nonneg_left (hX j)
      (show 0 ≤ b*c^(j+1) by positivity)
    have hA : b*|A j| ≤ (K j : ℤ)+b*c^(j+1) := by
      apply le_of_mul_le_mul_left ?_ (hM j)
      change (b*c^(j+1))*|X j| ≤ (b*c^(j+1))*M j at hright
      nlinarith only [hleft, hright, ih]
    have hE' : E (j+1) = -((j : ℤ)+1)*(E j + A j) := by
      simpa only [E,M,Nat.cast_add,Nat.cast_one, ← add_assoc] using hE j
    have hm : M (j+1) = M j+1 := by simp [M,add_assoc]
    have hpower : b*c^(j+1) ≤ M (j+1)*c^j := by
      rw [pow_succ]
      have h1 : c*b ≤ M (j+1) := by dsimp [M]; omega
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c^j by positivity)
      nlinarith only [h2]
    have hEA : b*|E j+A j| ≤ M (j+1)*(K j : ℤ) + M (j+1)*c^j := by
      have h := mul_le_mul_of_nonneg_left (abs_add_le (E j) (A j)) hb.le
      rw [hm] at hpower ⊢
      nlinarith only [h,ih,hA,hpower]
    rw [hE', abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (j : ℤ)+1), hK]
    have h := mul_le_mul_of_nonneg_left hEA (show 0 ≤ (j : ℤ)+1 by positivity)
    nlinarith only [h]

/-- Two different checkpoint states cannot merge at this time unless the
base is at most the stated factorial bound. -/
theorem base_le_of_collision (b c r s j : ℕ) (hb : 0 < b)
    (hr : r < c) (hs : s < c) (hrs : r ≠ s)
    (collision : rumorSeq b (c*b) (b*r) j = rumorSeq b (c*b) (b*s) j) :
    b ≤ bound c j := by
  wlog hlt : s < r generalizing r s
  · exact this (r := s) (s := r) hs hr hrs.symm collision.symm (by omega)
  have hc : 0 < c := by omega
  let X (j : ℕ) : ℤ := (rumorSeq b (c*b) (b*r) j : ℤ) -
    (rumorSeq b (c*b) (b*s) j : ℤ)
  let q (u j : ℕ) : ℤ :=
    ((b*rumorSeq b (c*b) (b*u) j)/(j+1+c*b) : ℕ)
  let D (j : ℕ) : ℤ := q r j - q s j
  let A : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) ((r : ℤ)-s)
    (fun k a => -((k : ℤ)+1)*a + (c : ℤ)^(k+1)*(X k-(c : ℤ)*D k))
  have hA0 : A 0 = ((r : ℕ)-s : ℕ) := by
    change (r : ℤ)-s = ((r-s : ℕ) : ℤ)
    exact (Nat.cast_sub hlt.le).symm
  have hA (k : ℕ) : A (k+1) = -((k : ℤ)+1)*A k +
      (c : ℤ)^(k+1)*(X k-(c : ℤ)*D k) := rfl
  have hnz : A j ≠ 0 := no_cancellation (by omega : 0 < r-s) (by omega : r-s < c)
    A (fun k => X k-(c : ℤ)*D k) hA0 (by simpa only [Nat.cast_add_one] using hA) j
  have hX (k : ℕ) : |X k| ≤ (c : ℤ)*b+k := by
    have h1 : (rumorSeq b (c*b) (b*r) k : ℤ) < (c : ℤ)*b+k :=
      by exact_mod_cast state_lt b c r k hb hr
    have h2 : (rumorSeq b (c*b) (b*s) k : ℤ) < (c : ℤ)*b+k :=
      by exact_mod_cast state_lt b c s k hb hs
    dsimp [X]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hrec (k : ℕ) : X (k+1) = (b : ℤ)*X k - ((c : ℤ)*b+k+1)*D k := by
    dsimp only [X,D,q]
    linear_combination quotient_identity b c r k - quotient_identity b c s k
  have hE (k : ℕ) : ((c : ℤ)*b+k+1)*A (k+1)-(c : ℤ)^(k+2)*X (k+1) =
      -((k : ℤ)+1)*(((c : ℤ)*b+k)*A k-(c : ℤ)^(k+1)*X k+A k) := by
    rw [hA,hrec,pow_succ _ (k+1)]
    ring
  have he0 : (c : ℤ)*b*A 0-(c : ℤ)*X 0 = 0 := by
    simp [A,X,rumorSeq]
    ring
  have he := error_estimate (by exact_mod_cast hb : (0 : ℤ) < b)
    (by exact_mod_cast hc : (0 : ℤ)<c) A X (bound c) rfl
    (fun k => by simp [bound]) hX he0 hE j
  have hXj : X j = 0 := by simp [X,collision]
  have hm : 0 < (c : ℤ)*b+j := by positivity
  rw [hXj,mul_zero,sub_zero,abs_mul,abs_of_pos hm] at he
  have hi : (1 : ℤ) ≤ |A j| := by
    have := abs_pos.mpr hnz
    omega
  have hbi := mul_le_mul_of_nonneg_left hi (show 0 ≤ (b : ℤ) by positivity)
  have hbj : (b : ℤ)*|A j| ≤ (bound c j : ℤ) := by
    apply le_of_mul_le_mul_left ?_ hm
    nlinarith only [he]
  have hbl := mul_le_mul_of_nonneg_left hi (show 0 ≤ (b : ℤ) by positivity)
  exact_mod_cast (show (b : ℤ) ≤ (bound c j : ℤ) by simpa using le_trans hbl hbj)

end CheckpointDelay

/-!
Write K(c,j) for the bound in the theorem. Its recursion gives
K(c,j) = j! * Σ_{k<j} c^k/k!, hence K(c,j) ≤ exp(c) * j!.
At any fixed ratio c, all c initial states br at modulus cb therefore
stay pairwise distinct through time T whenever b > exp(c) * T!.

For c=2 this gives a sharp lower envelope for the first-zero time τ(b)
from b at modulus 2b. The rest of this paragraph is an asymptotic
deduction in prose. Use +∞ for τ(b) if the orbit never reaches zero.
The checkpoint bound implies liminf τ(b) log log b / log b ≥ 1.
For the converse use the dyadic times T in teamwong111's reduction R3
(lefttosolve2/open-math-agents PR 221440). That reduction constructs
b_T=T*(-u_T-1/2) with τ(b_T)≤T, where u_7=13/8 and
u_(j+1)=-(j/2)*u_j-fract(u_j/2). For j≥7 the absolute values grow,
and (j/3)*|u_j| ≤ |u_(j+1)| ≤ j*|u_j|. Therefore
log b_T = T log T + O(T) and the liminf is exactly 1.
-/
