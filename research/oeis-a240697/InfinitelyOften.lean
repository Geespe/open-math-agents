import OMAStatements.S_oeis_a240697

/-!
# Infinitely many small positive A240697 terms and bounded gaps between primes

Both implications work with the *same* bound B. In the reverse direction
keep the first odd prime pair at each distance d ≤ B. Any later pair beyond
all these first occurrences supplies a second copy of its own gap.
-/

namespace A240697Often

open OMA.S_oeis_a240697

def Gaps (B : ℕ) : Prop :=
  ∀ M : ℕ, ∃ p q : ℕ, M < p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q - p ≤ B ∧
    ∀ t : ℕ, p < t → t < q → ¬ t.Prime

private lemma attained {n : ℕ} (h : 0 < a n) : IsGap n (a n) := by
  have hn : {d : ℕ | IsGap n d}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    rw [a, he, Nat.sInf_empty] at h
    omega
  exact Nat.sInf_mem (s := {d : ℕ | IsGap n d}) hn

theorem often_iff (B : ℕ) :
    (∀ M : ℕ, ∃ n : ℕ, M < n ∧ 0 < a n ∧ a n ≤ B) ↔ Gaps B := by
  constructor
  · intro h M
    obtain ⟨n, hn, hpos, hb⟩ := h M
    obtain ⟨x, y, p, q, _, _, hp, hq, _, hy, hpq, h₁, h₂, hd⟩ := attained hpos
    let S := {r : ℕ | p < r ∧ r.Prime}
    have hmem : q ∈ S := ⟨hpq, hq⟩
    have hle : sInf S ≤ q := Nat.sInf_le hmem
    have hr : p < sInf S ∧ (sInf S).Prime := Nat.sInf_mem (s := S) ⟨q, hmem⟩
    refine ⟨p, sInf S, by omega, hp, hr.2, hr.1, by omega, ?_⟩
    intro t hpt htr ht
    exact (not_le.mpr htr) (Nat.sInf_le (s := S) ⟨hpt, ht⟩)
  · intro h M
    let S (d : ℕ) := {x : ℕ | 2 < x ∧ x.Prime ∧ (x+d).Prime}
    let first (d : ℕ) := sInf (S d)
    let top := (Finset.range (B+1)).sup first
    obtain ⟨p, q, hp, hpp, hqq, hpq, hb, _⟩ := h (2*M + top + B + 2)
    let d := q-p
    have hpd : p+d = q := by dsimp [d]; omega
    have hm : p ∈ S d := ⟨by omega, hpp, hpd.symm ▸ hqq⟩
    have hfirst : 2 < first d ∧ (first d).Prime ∧ (first d + d).Prime :=
      Nat.sInf_mem (s := S d) ⟨p, hm⟩
    obtain ⟨hx, hxp, hxp'⟩ := hfirst
    have hbound : first d ≤ top :=
      Finset.le_sup (f := first) (Finset.mem_range.mpr (by dsimp [d]; omega))
    have xo : first d % 2 = 1 := hxp.eq_two_or_odd.resolve_left (by omega)
    have qo : q % 2 = 1 := hqq.eq_two_or_odd.resolve_left (by omega)
    let n := (first d + q) / 2
    have he : first d + q = 2*n := by unfold n; omega
    have hg : IsGap n d := ⟨first d, first d + d, p, q, hxp, hxp', hpp, hqq,
      by omega, by omega, hpq, he, by omega, by omega⟩
    have ha : IsGap n (a n) := Nat.sInf_mem (s := {i : ℕ | IsGap n i}) ⟨d, hg⟩
    have hal : a n ≤ d := Nat.sInf_le (s := {i : ℕ | IsGap n i}) hg
    obtain ⟨u,v,_,_,_,_,_,_,hu,_,_,_,_,huv⟩ := ha
    exact ⟨n, by omega, by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/reductions/oeis-a240697.R1.lean#L9-L24 (via LTS Wiki)
private theorem exists_small_gap (n : ℕ) (h : ∃ d ≤ 6, IsGap n d) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  obtain ⟨d, hd, hg⟩ := h
  have hle : a n ≤ d := Nat.sInf_le (s := {x | IsGap n x}) hg
  have ha : IsGap n (a n) := Nat.sInf_mem (s := {x | IsGap n x}) ⟨d, hg⟩
  obtain ⟨p1, p2, p3, p4, hp1, hp2, _, hp4, h12, h23, h34, h14, _, hap⟩ := ha
  have h1 : p1 % 2 = 1 := by
    rcases hp1.eq_two_or_odd with h | h
    · rcases hp4.eq_two_or_odd with hf | hf <;> omega
    · exact h
  have h2 : p2 % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h | h
    · have := hp1.two_le
      omega
    · exact h
  omega

theorem infinitely_many_iff_gaps_six :
    (∀ M : ℕ, ∃ n : ℕ, M < n ∧ n ∉ listed ∧ (a n = 2 ∨ a n = 4 ∨ a n = 6)) ↔ Gaps 6 := by
  rw [← often_iff]
  constructor
  · intro h M
    obtain ⟨n, hn, _, ha⟩ := h M
    exact ⟨n, hn, by omega, by omega⟩
  · intro h M
    obtain ⟨n, hn, ha, hb⟩ := h (M+5804)
    have hu : n ∉ listed := by
      simp only [listed, Finset.mem_insert, Finset.mem_singleton]
      omega
    exact ⟨n, by omega, hu, exists_small_gap n ⟨a n, hb, attained ha⟩⟩

#print axioms infinitely_many_iff_gaps_six
end A240697Often
