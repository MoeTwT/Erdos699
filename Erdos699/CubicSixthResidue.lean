module

public import Erdos699.CubicNoSmooth
public import Erdos699.CubicMarkedDescent
import all Erdos699.CubicHessianPowers

/-!
# A congruence on the retained power of two

In the terminal case with a single factor of three in the last coefficient,
the cubic model forces the power of two to have exponent one modulo three.
This is independent of the odd cube retained in the sixth-power descent.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem cube_nine (x : ℤ) : x^3%9=0 ∨ x^3%9=1 ∨ x^3%9=8 := by
  have h := (Int.mod_modEq x 9).pow 3
  change (x%9)^3%9=x^3%9 at h
  rw [← h]
  have := Int.emod_nonneg x (by decide : (9:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 9)
  interval_cases x%9 <;> decide

private theorem power_nine {b v : ℕ} {y : ℤ}
    (hu : ¬ 3 ∣ v) (h : (9:ℤ) ∣ 2*y^3+2^b*(v:ℤ)^3) : b%3=1 := by
  have hp : (2:ℤ)^(b%6) ≡ 2^b [ZMOD 9] := by
    have hm := (show (1:ℤ) ≡ 2^6 [ZMOD 9] by decide).pow (b/6)
    rw [one_pow,← pow_mul] at hm
    simpa only [mul_one,← pow_add,Nat.mod_add_div] using hm.mul_left ((2:ℤ)^(b%6))
  have hh : (9:ℤ) ∣ 2*(y^3%9)+2^(b%6)*((v:ℤ)^3%9) :=
    Int.modEq_zero_iff_dvd.mp ((((Int.mod_modEq (y^3) 9).mul_left 2).add
      (hp.mul (Int.mod_modEq ((v:ℤ)^3) 9))).trans (Int.modEq_zero_iff_dvd.mpr h))
  have hy := cube_nine y
  have hv := cube_nine v
  have hv' : (v:ℤ)^3%9 ≠ 0 := by
    intro h0
    have h3 := Int.prime_three.dvd_of_dvd_pow (by omega : (3:ℤ) ∣ (v:ℤ)^3)
    exact hu (by exact_mod_cast h3)
  have hb := Nat.mod_lt b (by decide : 0 < 6)
  rw [show b%3=b%6%3 by omega]
  interval_cases b%6 <;> norm_num at hh ⊢ <;> omega

/-- The equation is tested modulo 27 before the factor of three is
cancelled. Both remaining odd cubes are units modulo nine. -/
theorem three_tail_index (f : Binary) {b v : ℕ} (hv : f.Valid) (hd : f.disc=1944)
    (ht : f.d= -(2^b:ℤ)*3*v^3) (hu : ¬ 3 ∣ v) : b%3=1 := by
  obtain ⟨x,y,hx,-⟩ := rep1944 hv hd
  rw [ht] at hx
  have hx3 : (3:ℤ) ∣ x^3 := ⟨3*x*y^2-2*y^3-2^b*v^3,by linarith only [hx]⟩
  obtain ⟨z,hz⟩ := Int.prime_three.dvd_of_dvd_pow hx3
  rw [hz] at hx
  exact power_nine (y:=y) hu ⟨z*y^2-z^3,by linarith only [hx]⟩

theorem sixth_residue (f : Binary) {e h r u a : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (ht : f.d= -(2^a:ℤ)) (he : e=2^h*3^r*u^6) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (hr : r%6=1) : (a+(h-3)/2)%3=1 := by
  have h4 := f.disc_four hd
  rw [he] at h4
  have hm : (2^h*3^r)%4=0 ∨ (2^h*3^r)%4=1 := by
    have := six_mod (k:=2^h*3^r) hu
    omega
  have he' : f.disc=((2^h*3^r:ℕ):ℤ)*((1:ℕ):ℤ)^2*u^6 := by rw [hd,he]; simp
  obtain ⟨g,v,s,hg,hgd,hus,hgt,-⟩ := f.marked_scales hv ht he' hm (by decide) hu hu3 ⟨1,0,by simp⟩
  have hv3 : ¬ 3 ∣ v := fun hh => hu3 (hh.trans (by rw [hus]; exact dvd_mul_right _ _))
  have hgt' : g.d= -(2^a:ℤ)*v^3 := by rw [hgt,ht,Nat.cast_one,mul_one,mul_comm]
  obtain ⟨l,b,w,hl,hld,hb,hlt,hw⟩ := g.smooth_to_1944_indexed hg hgd hgt' hv3
  rw [hw.mpr hr] at hlt
  rw [← hb]
  exact l.three_tail_index hl hld (by simpa using hlt) hv3

end Erdos699I3.Hessian.Binary

namespace Erdos699I3

/-- A restriction on the exponents of the actual row and discriminant
valid for arbitrary sixth powers whose base is coprime to six. -/
theorem i3_sixth_residue {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧ d^4*e=C ∧
      ∀ h r u : ℕ, e=2^h*3^r*u^6 → Odd u → ¬ 3 ∣ u → r%6=1 → (a+(h-3)/2)%3=1 := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,?_⟩
  intro h r u hx hu hu3 hr
  exact f.sixth_residue ⟨ho,h8,hc⟩ hnd hf hx hu hu3 hr

end Erdos699I3
