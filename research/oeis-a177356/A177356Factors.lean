import OMAStatements.S_oeis_a177356

/-! Repeated quotient-digit blocks in the rumor recurrence.
The last theorem tests collinearity at any three starts, without assuming termination. -/
namespace RumorFactors
open OMA.S_oeis_a177356

def digit (b n z k : ℕ) : ℕ :=
  (b * rumorSeq b n z k) / (k + 1 + n)

def state (b n z k : ℕ) : ℤ := rumorSeq b n z k

theorem step (b n z k : ℕ) :
    state b n z (k+1) = (b : ℤ) * state b n z k -
      ((k : ℤ) + 1 + n) * digit b n z k := by
  have h := Nat.mod_add_div (b * rumorSeq b n z k) (k + 1 + n)
  zify at h
  unfold state digit
  rw [rumorSeq]
  push_cast at h ⊢
  linarith

/-- Twice the signed area for three orbit points starting at i,j,k
and advanced by t common steps. The horizontal gaps stay constant. -/
def det (b n z i j k t : ℕ) : ℤ :=
  ((k : ℤ) - j) * state b n z (i+t) +
  ((j : ℤ) - i) * state b n z (k+t) -
  ((k : ℤ) - i) * state b n z (j+t)

theorem det_scale (b n z i j k L : ℕ)
    (same : ∀ t < L, digit b n z (i+t) = digit b n z (j+t) ∧
                        digit b n z (k+t) = digit b n z (j+t)) :
    det b n z i j k L = (b : ℤ)^L * det b n z i j k 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prev := ih (fun t ht => same t (by omega))
    obtain ⟨hi, hk⟩ := same L (by omega)
    rw [pow_succ, mul_right_comm, ← prev]
    unfold det
    simp only [← Nat.add_assoc, step, Nat.cast_add, hi, hk]
    ring

theorem state_bounds (b n z p : ℕ) (hp : 0 < p) :
    0 ≤ state b n z p ∧ state b n z p < (n : ℤ) + p := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h := Nat.mod_lt (b * rumorSeq b n z p) (by omega : 0 < p+1+n)
  unfold state
  rw [rumorSeq]
  exact ⟨by positivity, by exact_mod_cast (by omega : _ < n + (p+1))⟩

/-- Identical L-digit blocks at i < j < k force collinearity whenever the
horizontal span times the final modulus fits within b^L. -/
theorem collinear (b n z i j k L : ℕ) (hij : i < j) (hjk : j < k)
    (hL : 0 < L) (size : (k-i)*(n+k+L) ≤ b^L)
    (same : ∀ t < L, digit b n z (i+t) = digit b n z (j+t) ∧
                        digit b n z (k+t) = digit b n z (j+t)) :
    det b n z i j k 0 = 0 := by
  let M : ℤ := (n : ℤ) + k + L
  have bounds (p : ℕ) (hp : p ≤ k) :
      0 ≤ state b n z (p+L) ∧ state b n z (p+L) < M := by
    obtain ⟨hl, hu⟩ := state_bounds b n z (p+L) (by omega)
    exact ⟨hl, by dsimp [M]; push_cast at hu; omega⟩
  obtain ⟨il, iu⟩ := bounds i (by omega)
  obtain ⟨jl, ju⟩ := bounds j (by omega)
  obtain ⟨kl, ku⟩ := bounds k (by omega)
  have a : 0 < (k : ℤ) - j := by omega
  have c : 0 < (j : ℤ) - i := by omega
  have e : 0 < (k : ℤ) - i := by omega
  have radius : ((k : ℤ) - i) * M ≤ (b : ℤ)^L := by
    dsimp [M]
    rw [← Nat.cast_sub (by omega : i ≤ k)]
    exact_mod_cast size
  have upper : det b n z i j k L < ((k : ℤ) - i)*M := by
    unfold det
    nlinarith only [mul_lt_mul_of_pos_left iu a, mul_lt_mul_of_pos_left ku c,
      mul_nonneg e.le jl]
  have lower : -(((k : ℤ) - i)*M) < det b n z i j k L := by
    unfold det
    nlinarith only [mul_nonneg a.le il, mul_nonneg c.le kl, mul_lt_mul_of_pos_left ju e]
  have scale := det_scale b n z i j k L same
  have pb : 0 ≤ (b : ℤ)^L := by positivity
  by_contra h
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have h1 : det b n z i j k 0 ≤ -1 := by omega
    linarith only [mul_le_mul_of_nonneg_left h1 pb, scale, lower, radius]
  · have h1 : 1 ≤ det b n z i j k 0 := by omega
    linarith only [mul_le_mul_of_nonneg_left h1 pb, scale, upper, radius]

end RumorFactors

/-!
## Counting distinct blocks

Here is the counting argument that uses `RumorFactors.collinear`. This part
is a mathematical proof in prose. Only the lemmas above are formalized here.

Write P(L) for the number of distinct length-L quotient blocks of one
infinite positive orbit. Restart after the first step, at offset n, so that
all states satisfy 0 < z_j < n+j. Take positive integers N,L with
N(n+N+L) ≤ b^L and consider starts 0 through N.

For a length-L word appearing at least twice, its occurrence points
(n+j,z_j) determine one nonvertical line. The theorem above puts every
further occurrence on that same line. Build a directed graph on length-L
words. Include an edge for each length-(L+1) word used twice or more at
starts 0 through N-1, from its prefix to its suffix. If d is its first
digit, T_d(m,z)=(m+1,bz-d(m+1)) carries the entire prefix line onto the
suffix line, since this holds at two distinct occurrence points.

A cycle would give an invariant line for the composition of its digit
maps. Write the cycle word as a power of a primitive word of length t.
For this root let A=Σ d_i b^(t-i), C=Σ i d_i b^(t-i) (1 ≤ i ≤ t),
and D=b^t-1. The root map is (m,z) ↦ (m+t,b^t z-A m-C).
Matching the slope and constant term gives its unique invariant graph
z=(A/D)m+(CD+tA)/D². It is invariant under every positive power.
The same coefficient calculation gives uniqueness for the power as well,
so the cycle line must be this graph. An integer point on it forces
D to divide tA. If 0<A<D, the reduced denominator q of A/D divides t.
But A/D has the periodic base-b expansion given by the primitive root.
Since q is coprime to b, long division cycles through at most q-1
nonzero remainders, so t ≤ q-1. For A=0 or A=D the invariant line is
respectively z=0 or z=m+b/(b-1). Neither contains a positive normalized
orbit point. This proves that the graph has no directed cycle.

The actual N+1 visits to length-L words form a walk. Cut at the transitions
whose length-(L+1) word occurs only once in that walk. There are at most
P(L+1) cuts. The remaining paths each visit at most P(L) vertices by
acyclicity. Hence N+1 ≤ P(L)(P(L+1)+1).
This finite inequality already holds if the states stay positive only up
to N+L and P counts just the words in that window.
For fixed n and all sufficiently large L, N=⌊b^(L/2)/2⌋ satisfies the
window inequality. Since P(L) ≤ P(L+1), it follows that
liminf log(P(L))/L ≥ log(b)/4. The argument leaves positive-entropy
quotient words as possible counterexamples to universal termination.
-/
