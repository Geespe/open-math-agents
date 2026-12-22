import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1

-- Step oeis-a066023.R4.H1.R1.H1.R1.H2
-- Credit: @Geespe
-- Direct proof without using the integral point on 405c1.
-- Signed phase as in the reduction oeis-a066023.R4.H1.R1.H3.R1.H1.R1.
-- Residual sextic argument as in the R4.H1.R2 proposal, PR 217272.

namespace SeventhFixed

def F (z : ℤ) : ℤ := z^6-z^5+z^4-z^3+z^2-z+1

theorem fixed {n a b k : ℤ} (hb : 0 < b) (hba : b < a) (ha : a < n)
    (hcop : IsCoprime a b) (hg : (a-b)^2 < a)
    (hk : k*(a*n^2+b)+a=b*n^5) (hi : n+1 ∣ k+1) :
    n^2*k ≡ 2*n^5+n^4+n^3+1 [ZMOD a*n^2+b] ∨
    ¬ (a*n^2+b ∣ n^7+1) := by
  by_cases hd : a*n^2+b ∣ n^7+1
  · left
    let S := a*n^2+b
    let Q := a^2-a*b+b^2
    let Z := a*(k-n)-b*(n^3-2*n-1)
    obtain ⟨v,hv⟩ := hi
    let t := a*(v-1)-b*(n^2-n-1)
    have ht : Z = (n+1)*t := by
      dsimp only [t,Z]
      linear_combination a*hv
    have hn : 0 < n := by omega
    have hp : 0 < a := by omega
    have hS : 0 < S := by dsimp [S]; positivity
    have he : S*t = n*Q-(a-b)^2*n^2-(a^2-b^2) := by
      apply mul_left_cancel₀ (show n+1≠0 by omega)
      dsimp only [Q,S,Z] at *
      linear_combination a*hk-(a*n^2+b)*ht
    have hQ : Q < a^2 := by dsimp [Q]; nlinarith only [mul_pos hb (sub_pos.mpr hba)]
    have hQ' : a^2-b^2 ≤ n*Q := by
      dsimp only [Q]
      nlinarith only [mul_nonneg (show 0≤n-2 by omega)
        (show 0≤a^2-a*b+b^2 by nlinarith only [mul_pos hp (sub_pos.mpr hba),sq_nonneg b]),
        sq_nonneg (a-b),sq_nonneg b]
    have hlt : S*t < S := by
      rw [he]
      dsimp only [S]
      nlinarith only [mul_lt_mul_of_pos_left hQ hn,
        mul_lt_mul_of_pos_left ha (show 0<a*n by positivity),
        sq_nonneg ((a-b)*n),pow_lt_pow_left₀ hba hb.le (by decide : (2:ℕ)≠0),hb]
    have hgt : -S < S*t := by
      rw [he]
      dsimp only [S]
      nlinarith only [hQ',mul_lt_mul_of_pos_right hg (sq_pos_of_pos hn),hb]
    have hzero : t=0 := by
      have h₁ : -1<t := lt_of_mul_lt_mul_left (by simpa using hgt) hS.le
      have h₂ : t<1 := lt_of_mul_lt_mul_left (by simpa using hlt) hS.le
      omega
    rw [hzero,mul_zero] at ht
    have h0 : S ∣ k-(-n^5+2*n^3+n^2+n) := by
      have hcop' : IsCoprime a S := by
        dsimp only [S]
        rw [add_comm]
        exact hcop.add_mul_left_right _
      apply hcop'.symm.dvd_of_dvd_mul_left
      refine ⟨n^3-2*n-1,?_⟩
      dsimp only [S,Z] at *
      linear_combination ht
    apply Int.modEq_iff_dvd.mpr
    rw [show 2*n^5+n^4+n^3+1-n^2*k =
      (n^7+1)-n^2*(k-(-n^5+2*n^3+n^2+n)) by ring]
    exact dvd_sub hd (h0.mul_left (n^2))
  · exact Or.inr hd

theorem residual {n a b D k : ℤ}
    (hcop : IsCoprime a b) (hbase : n^7+1=D*(a*n^2+b)) (hD : 0<D)
    (hl : b*D=k*n^2+1) (hr : n^7+1 ∣ k^7+1) :
    a*n^2+b ∣ F (n^2*k) := by
  have hnb : IsCoprime (n^2) b := ⟨D*a-n^5,D,by linear_combination -hbase⟩
  have hs : IsCoprime (a*n^2+b) b := by
    simpa only [mul_one] using (hcop.mul_left hnb).add_mul_left_left 1
  apply hs.dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := hr
  refine ⟨n^14*t-(n^7-1),?_⟩
  apply mul_left_cancel₀ hD.ne'
  calc
    D*(b * F (n^2*k)) = (n^2*k+1)*F (n^2*k) := by rw [←mul_assoc,mul_comm D b,hl,mul_comm k]
    _ = (n^2*k)^7+1 := by unfold F; ring
    _ = (n^7+1)*(n^14*t-(n^7-1)) := by linear_combination n^14*ht
    _ = D*((a*n^2+b)*(n^14*t-(n^7-1))) := by rw [hbase,mul_assoc]

set_option maxHeartbeats 6000000 in
theorem certificate (n : ℤ) :
    1481494-2030*n =
    (-4161*n^5+19453*n^4-33584*n^3+34196*n^2-21191*n+6376)*F (2*n^5+n^4+n^3+1) +
    (266304*n^29-179776*n^28-234128*n^27-1269120*n^26-1386532*n^25-985492*n^24
    -2109767*n^23-1435850*n^22-2778426*n^21-1586908*n^20-159804*n^19-1434658*n^18
    +121190*n^17-734485*n^16+557353*n^15+1721292*n^14-588952*n^13+26518*n^12
    -197404*n^11-280856*n^10+181081*n^9-1638729*n^8-1494024*n^7-5184*n^6
    -48118*n^5+39448*n^4-19740*n^3-15035*n^2+1494279*n+1475118)*F n := by
  unfold F
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem finite_check : ∀ x : Fin 400, 11 ≤ x.val →
    Nat.gcd (x.val^7+1) (1481494-2030*x.val) ≤ 10*x.val^2 ∨
    x.val=13 ∨ x.val=34 := by decide +kernel

end SeventhFixed


open SeventhFixed

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1.H2 := by
  intro n a b D k hn hb _ hcop ha _ _ _ hi hd hbase _ _ had hl _ _ h3 hg hdn _ hr
  have hgap : 3 ≤ a-b := by omega
  have ha10 : 10 ≤ a := by
    have hh := Nat.pow_le_pow_left hgap 2
    norm_num at hh
    omega
  have hn11 : 11 ≤ n := by omega
  let S := a*n^2+b
  have hs : 10*n^2<S := by
    dsimp only [S]
    have h := Nat.mul_le_mul_right (n^2) ha10
    omega
  have hsn : S ∣ n^7+1 := ⟨D,by rw [hbase,mul_comm]⟩
  have hlin : (S:ℤ) ∣ 1481494-2030*(n:ℤ) := by
    have hba : (b:ℤ)<a := by exact_mod_cast (show b<a by omega)
    have haz : (a:ℤ)<n := by exact_mod_cast ha
    have hbz : (0:ℤ)<b := by exact_mod_cast hb
    have hcopz : IsCoprime (a:ℤ) (b:ℤ) := Nat.Coprime.isCoprime hcop
    have hsZ : (S:ℤ)=(a:ℤ)*n^2+b := by dsimp only [S]; push_cast; rfl
    have hdZ : (n:ℤ)^7+1=D*((a:ℤ)*n^2+b) := by exact_mod_cast hbase
    have hadZ : (a:ℤ)*D+k=(n:ℤ)^5 := by exact_mod_cast had
    have hlZ : (b:ℤ)*D=(k:ℤ)*n^2+1 := by exact_mod_cast hl
    have hk : (k:ℤ)*((a:ℤ)*n^2+b)+a=(b:ℤ)*n^5 := by
      linear_combination (b:ℤ)*hadZ-(a:ℤ)*hlZ
    have hgZ : ((a:ℤ)-b)^2<a := by
      have h := Nat.cast_lt (α:=ℤ) |>.mpr hg
      push_cast [Nat.cast_sub (show b≤a by omega)] at h
      exact h
    have hD : (0:ℤ)<D := by
      have h : 0<D := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hbase; omega)
      exact_mod_cast h
    have hph := (fixed hbz hba haz hcopz hgZ hk (by exact_mod_cast hi)).resolve_right
      (not_not.mpr ⟨(D:ℤ),by rw [hdZ,mul_comm]⟩)
    have hh := residual hcopz hdZ hD hlZ (by exact_mod_cast hr)
    have hpol : (a:ℤ)*n^2+b ∣ F (2*(n:ℤ)^5+n^4+n^3+1) := by
      have htr := (((((hph.pow 6).sub (hph.pow 5)).add (hph.pow 4)).sub
        (hph.pow 3)).add (hph.pow 2)).sub hph
      exact Int.modEq_zero_iff_dvd.mp (((htr.add (Int.ModEq.refl 1)).symm).trans
        (Int.modEq_zero_iff_dvd.mpr hh))
    have hf : (a:ℤ)*n^2+b ∣ F n := by
      obtain ⟨v,hv⟩ := hd
      have hvz : (D:ℤ)=((n:ℤ)+1)*v := by exact_mod_cast hv
      refine ⟨(v:ℤ),?_⟩
      apply mul_left_cancel₀ (show (n:ℤ)+1≠0 by omega)
      unfold F
      linear_combination hdZ+((a:ℤ)*n^2+b)*hvz
    rw [hsZ,certificate]
    exact dvd_add (hpol.mul_left _) (hf.mul_left _)
  have h400 : n<400 := by
    by_contra! h
    have hs' : 10*(n:ℤ)^2<S := by exact_mod_cast hs
    have hn' : (400:ℤ)≤n := by exact_mod_cast h
    have hz : 1481494-2030*(n:ℤ)=0 := by
      apply Int.eq_zero_of_abs_lt_dvd hlin
      apply abs_lt.mpr
      constructor <;> nlinarith only [hs',hn',sq_nonneg ((n:ℤ)-400)]
    omega
  have hnat : S ∣ 1481494-2030*n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub (by omega : 2030*n ≤ 1481494)]
    exact_mod_cast hlin
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (show 0<n^7+1 by omega))
    (Nat.dvd_gcd hsn hnat)
  have hsmall := finite_check ⟨n,h400⟩ hn11
  simp only at hsmall
  have he : n=13 ∨ n=34 := by omega
  have hu : a-b ≤ 5 := by
    by_contra! h
    have hz := Nat.pow_le_pow_left (show 6≤a-b by omega) 2
    norm_num at hz
    omega
  rcases he with rfl | rfl <;>
    rcases (show a-b=3 ∨ a-b=4 ∨ a-b=5 by omega) with e|e|e <;>
    rw [e] at hdn <;> norm_num at hdn
