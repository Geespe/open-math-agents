import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Gaps in every search near finitely many rational positions

For any K and any requested lower bound M, a block of K+1 consecutive
indices above M has the following property. Every prime partition p+q=2n
avoids |b*p-a*n| ≤ K for every denominator b in [1,K] and 0 ≤ a ≤ 2b.
By symmetry the same holds for q. This also applies to both partitions
in any A240697 witness. The proof requires no assumption about their existence.
-/

namespace RationalAvoidance

/-- The last D-1 positions before a multiple of D! cannot be large primes. -/
lemma before_multiple {D z x : ℕ} (h : D.factorial ∣ z) (hx : D < x)
    (hl : x+2 ≤ z) (hu : z ≤ x+D) : ¬ x.Prime := by
  intro hp
  have dv : z-x ∣ z := dvd_trans (Nat.dvd_factorial (by omega) (by omega)) h
  have hdx : z-x ∣ x := by
    have h' := Nat.dvd_sub dv (dvd_refl (z-x))
    rwa [show z-(z-x) = x by omega] at h'
  have := (Nat.dvd_prime_two_le hp (by omega : 2 ≤ z-x)).mp hdx
  omega

private lemma upper_half {K n t b a x : ℕ}
    (hn : 6*K+4 < n) (ht : K+2 ≤ t) (ht' : t ≤ 2*K+2)
    (hm : (5*K+4).factorial * (5*K+4).factorial ∣ n+t)
    (hb : 0 < b) (hbk : b ≤ K) (hl : b ≤ a) (hu : a ≤ 2*b)
    (hp : x.Prime) (hx : b*x ≤ a*n+K) (hx' : a*n ≤ b*x+K) : False := by
  let D := 5*K+4
  obtain ⟨v,hv⟩ := (Nat.dvd_factorial hb (show b ≤ D by unfold D; omega))
  obtain ⟨w,hw⟩ := hm
  let Z := v * D.factorial * w
  have hz : n+t = b*Z := by
    change n+t = D.factorial*D.factorial*w at hw
    rw [hw, hv]
    unfold Z
    rw [hv]
    ring
  have hdiv : D.factorial ∣ a*Z :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hbig : D < x := by
    have h1 : b*n ≤ a*n := Nat.mul_le_mul_right n hl
    have h2 : K ≤ b*K := Nat.le_mul_of_pos_left K hb
    have h3 : n ≤ x+K := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_add]; omega : b*n ≤ b*(x+K)) hb
    unfold D
    omega
  have hlow : x+2 ≤ a*Z := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have h1 : b*(K+2) ≤ a*t := Nat.mul_le_mul hl ht
    have h2 : K ≤ b*K := Nat.le_mul_of_pos_left K hb
    rw [Nat.mul_add] at h1
    rw [Nat.mul_add, Nat.mul_left_comm b a Z, ← hz, Nat.mul_add]
    omega
  have hhigh : a*Z ≤ x+D := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have h1 : a*t ≤ 2*b*(2*K+2) := Nat.mul_le_mul hu ht'
    have h2 : K ≤ b*K := Nat.le_mul_of_pos_left K hb
    have h3 : b*D = b*K+2*b*(2*K+2) := by unfold D; ring
    rw [Nat.mul_left_comm b a Z, ← hz, Nat.mul_add, Nat.mul_add]
    omega
  exact before_multiple hdiv hbig hlow hhigh hp

/-- The common multiple works for both endpoints of every prime partition. -/
theorem avoid {K n t : ℕ} (hn : 6*K+4 < n) (ht : K+2 ≤ t) (ht' : t ≤ 2*K+2)
    (hm : (5*K+4).factorial * (5*K+4).factorial ∣ n+t)
    (b a p q : ℕ) (hb : 0 < b) (hbk : b ≤ K) (ha : a ≤ 2*b)
    (hp : p.Prime) (hq : q.Prime) (hs : p+q = 2*n) :
    b*p+K < a*n ∨ a*n+K < b*p := by
  by_contra! h
  rcases le_total b a with hba|hab
  · exact upper_half hn ht ht' hm hb hbk hba ha hp h.2 h.1
  · have he : b*p+b*q = 2*b*n := by rw [← Nat.mul_add, hs]; ring
    have hf : (2*b-a)*n = 2*b*n-a*n := Nat.sub_mul _ _ _
    have hg := Nat.mul_le_mul_right n ha
    exact upper_half hn ht ht' hm hb hbk (b := b) (a := 2*b-a)
      (by omega) (by omega) hq (by omega) (by omega)

theorem blocks (K M : ℕ) :
    ∃ N : ℕ, M < N ∧ ∀ n : ℕ, N ≤ n → n ≤ N+K →
    ∀ b a p q : ℕ, 0 < b → b ≤ K → a ≤ 2*b → p.Prime → q.Prime →
    p+q = 2*n → b*p+K < a*n ∨ a*n+K < b*p := by
  let F := (5*K+4).factorial
  let C := F*F*(M+8*K+10)
  have hf : 0 < F := Nat.factorial_pos _
  have hc : M+8*K+10 ≤ C := Nat.le_mul_of_pos_left _ (Nat.mul_pos hf hf)
  refine ⟨C-(2*K+2), by omega, ?_⟩
  intro n hn hn'
  apply avoid (t := C-n) (by omega : 6*K+4 < n) (by omega) (by omega)
  rw [show n+(C-n) = C by omega]
  exact dvd_mul_right _ _

#print axioms blocks
end RationalAvoidance

