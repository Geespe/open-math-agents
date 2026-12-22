import Mathlib

-- From Geespe’s earlier A066023 low-residue note, checked again here.
namespace Low7

def F (n : ℤ) := n^6-n^5+n^4-n^3+n^2-n+1

theorem excludes (n m : ℤ) (hn : 2 ≤ n) (hl : n < m) (hu : m < n^3)
    (hd : n^7+1 ∣ m^7+1) :
    ¬ (F n ∣ (m+1)*(m-n) ∨ F n ∣ (m+1)*(m+n^2) ∨ F n ∣ (m-n)*(m+n^2) ∨
       F n ∣ (m+1)*(n^3-m) ∨ F n ∣ (m-n)*(n^3-m) ∨ F n ∣ (m+n^2)*(n^3-m)) := by
  by_cases ht : n = 2
  · subst n
    norm_num at hu
    interval_cases m <;> norm_num at hd
  obtain ⟨t, h, he⟩ : ∃ t : ℤ, 0 ≤ t ∧ n = t+3 := ⟨n-3, by omega, by omega⟩
  have b : (n^3+1)*(n^3+n^2) < 2*F n := by
    rw [← sub_pos, F, he]
    ring_nf
    positivity
  have c : (n^3+n^2)^2 < 4*F n := by
    rw [← sub_pos, F, he]
    ring_nf
    positivity
  have e : 1 ≤ n^2 := by nlinarith
  have equal {x y : ℤ} (x0 : 0<x) (x1 : x ≤ m+1) (y0 : 0<y) (y1 : y ≤ m+n^2)
      (d : F n ∣ x*y) : x*y=F n := by
    have z := mul_pos x0 y0
    have w := (mul_le_mul (by omega : x ≤ n^3+1) (by omega : y ≤ n^3+n^2)
      y0.le (by omega)).trans_lt b
    have v := Int.le_of_dvd z d
    by_contra!
    have := Int.le_of_dvd (by omega : 0 < x*y - F n) (dvd_sub d (dvd_refl _))
    omega
  have last {x : ℤ} (x0 : 0<x) (x1 : x ≤ m+n^2) (d : F n ∣ x*(n^3-m)) : False := by
    have l := Int.le_of_dvd (mul_pos x0 (sub_pos.mpr hu)) d
    have r := mul_le_mul_of_nonneg_right x1 (sub_nonneg.mpr hu.le)
    nlinarith only [l,r,c,sq_nonneg (2*m+n^2-n^3)]
  obtain ⟨a, ha⟩ := hd
  have parity : ∀ u v w : ZMod 2, v^7+1=(u^7+1)*w →
      (v+1)*(v-u) ≠ u^6-u^5+u^4-u^3+u^2-u+1 ∧
      (v+1)*(v+u^2) ≠ u^6-u^5+u^4-u^3+u^2-u+1 := by decide +kernel
  obtain ⟨p,q⟩ := parity n m a (by simpa using congrArg (fun t : ℤ => (t : ZMod 2)) ha)
  rintro (d|d|d|d|d|d)
  all_goals first | exact last (by omega) (by omega) d |
    have k := equal (by omega) (by omega) (by omega) (by omega) d
    unfold F at k
  · apply p
    simpa using congrArg (fun t : ℤ => (t : ZMod 2)) k
  · apply q
    simpa using congrArg (fun t : ℤ => (t : ZMod 2)) k
  · let x := 2*m+n^2-n
    let y := 2*n^3-n^2+n
    have f : x^2=y^2+4*(n^2-n+1) := by
      dsimp [x,y]
      linear_combination 4*k
    have u : 0<x := by dsimp [x]; omega
    have v : 0 < 4*(n^2-n+1) ∧ 4*(n^2-n+1)<2*y+1 := by
      dsimp [y]
      rw [he]
      constructor
      · ring_nf
        positivity
      · rw [← sub_pos]
        ring_nf
        positivity
    have : y<x := by nlinarith only [f,u,v.1]
    nlinarith only [f,u,v.1,v.2, show y+1≤x by omega]
end Low7

#print axioms Low7.excludes
