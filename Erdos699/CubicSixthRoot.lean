module

public import Erdos699.CubicNoSmooth
public import Erdos699.CubicMarkedDescent
public import Erdos699.CubicMarkedDirections
public import Erdos699.CubicHessianSquare
public import Erdos699.CubicDiscriminantGCD
import all Erdos699.CubicU1944Rep
import all Erdos699.CubicHessianPowers

/-!
# The part of a sixth power away from the column coordinate

Suppose the discriminant is a product of powers of two and three and a
sixth power u⁶ coprime to six. Put s = gcd(u,X) and v = u/s. Then s³
divides X, whereas v is coprime to X and strictly greater than one.
The cubic T³ − 9T + 6 has a root modulo the full product 2^a v³.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- The marked identity gives a root modulo the full last coefficient.
No primitivity assumption on a vector in the representative is needed. -/
theorem root_1944 (f : Binary) (hf : f.Valid) (hd : f.disc=1944) :
    ∃ z : ℤ, f.d ∣ z^3-9*z+6 := by
  obtain ⟨u,v,s,t,hdet,hk,hk2⟩ := f.reduce (e:=1944) (by decide) hd
  let g := f.change u v s t
  have hgd : g.disc=1944 := by simp [g,change_disc,hdet,hd]
  obtain ⟨ha,hA⟩ := short1944 hgd (f.change_nonzero hf.2.2 hdet) hk hk2
  have hP : (g.P-162)*(g.P+162)=0 := by
    have h := g.norm
    rw [hgd,hA,ha] at h
    linarith only [h]
  let x := (f.b*u+2*f.c*v)*(u*t-v*s)
  have hx : 27*f.d ∣ x^3-3*g.A*x+g.P := by
    rw [show x^3-3*g.A*x+g.P=_ from f.marked_identity u v s t]
    exact (dvd_mul_right _ _).mul_right _
  rw [hA] at hx
  have hroot : ∃ y : ℤ, 27*f.d ∣ y^3-81*y+162 := by
    rcases mul_eq_zero.mp hP with h|h
    · refine ⟨x,?_⟩
      rw [show g.P=162 by omega] at hx
      exact hx
    · refine ⟨-x,?_⟩
      rw [show g.P= -162 by omega] at hx
      rw [show (-x)^3-81*(-x)+162= -(x^3-3*27*x+ -162) by ring]
      exact dvd_neg.mpr hx
  obtain ⟨y,hy⟩ := hroot
  have h3 : (3:ℤ) ∣ y^3 := by
    have := dvd_trans (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 27) _) hy
    omega
  obtain ⟨z,hz⟩ := Int.prime_three.dvd_of_dvd_pow h3
  obtain ⟨w,hw⟩ := hy
  rw [hz] at hw
  exact ⟨z,w,by linarith only [hw]⟩

private theorem smooth_unit (g : Binary) {p h r : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hd : g.disc=((2^h*3^r:ℕ):ℤ)) (ht : (p:ℤ) ∣ g.d) : ¬ p ∣ g.C.natAbs := by
  intro hC
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hc : (p:ℤ) ∣ g.c := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show g.c^2=g.C+3*g.b*g.d by unfold C; ring]
    exact dvd_add (Int.natAbs_dvd_natAbs.mp hC) (ht.mul_left _)
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,ht⟩ := ht
  have hdisc : (p:ℤ) ∣ g.disc := by
    refine ⟨p*g.b^2*c^2-4*(p:ℤ)^2*g.a*c^3-4*g.b^3*d-27*p*g.a^2*d^2+18*p*g.a*g.b*c*d,?_⟩
    unfold disc
    rw [hc,ht]
    ring
  rw [hd] at hdisc
  rcases hp.dvd_mul.mp (show p ∣ 2^h*3^r by exact_mod_cast hdisc) with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  exact (Nat.not_le.mpr hl) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private theorem sixth_support {n j G a d e X h r u v s : ℕ}
    (D : ColumnData n j G a d e X) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (he : e=2^h*3^r*u^6) (hus : u=v*s)
    (g : Binary) (hgd : g.disc=((2^h*3^r:ℕ):ℤ)) (hgt : (v:ℤ)^3 ∣ g.d)
    (hz : (d:ℤ)^2*((s:ℤ)^2*g.C)=3*X) :
    v.Coprime X ∧ s^3 ∣ X ∧ u.gcd X=s := by
  have hs : s ∣ u := by rw [hus]; exact dvd_mul_left _ _
  have hs0 := Nat.pos_of_dvd_of_pos hs hu.pos
  have hs3 : s.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hu3 (h.trans hs))).symm
  have hzn : s^2*(d^2*g.C.natAbs)=3*X := by
    have habs := congrArg Int.natAbs hz
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at habs
    rw [mul_left_comm]
    exact habs
  have hsX : s ∣ X := by
    apply hs3.dvd_of_dvd_mul_left
    rw [← hzn]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have cube (t : ℕ) (htu : t ∣ u) (htX : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ X) : t^3 ∣ X := by
    have hto : Odd t := by
      obtain ⟨w,hw⟩ := htu
      exact (Nat.odd_mul.mp (hw ▸ hu)).1
    apply D.cube_dvd hto (fun h => hu3 (h.trans htu)) _ htX
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd htu 6) _
  have hco : v.Coprime X := by
    apply Nat.coprime_of_dvd
    intro p hp hpv hpX
    have hpu : p ∣ u := hpv.trans (by rw [hus]; exact dvd_mul_right _ _)
    have hp2 : p ≠ 2 := fun h => hu.not_two_dvd_nat (h ▸ hpu)
    have hp3 : p ≠ 3 := fun h => hu3 (h ▸ hpu)
    have hl : 3 < p := by have := hp.two_le; omega
    have hpst : p*s ∣ u := by rw [hus]; exact Nat.mul_dvd_mul hpv (dvd_refl _)
    have hpsX : (p*s)^3 ∣ X := by
      apply cube _ hpst
      intro q hq hqt
      rcases hq.dvd_mul.mp hqt with h|h
      · exact h.trans hpX
      exact h.trans hsX
    have hpC : p ∣ d^2*g.C.natAbs := by
      apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hs0 2)
      rw [hzn]
      apply dvd_mul_of_dvd_right
      exact dvd_trans (show s^2*p ∣ (p*s)^3 from ⟨p^2*s,by ring⟩) hpsX
    have hpd : ¬ p ∣ d^2 := by
      intro hh
      have hle := Nat.le_of_dvd (show 0 < d by have := D.val; omega) (hp.dvd_of_dvd_pow hh)
      have := D.val
      omega
    have hpgt := (dvd_pow (show (p:ℤ) ∣ v by exact_mod_cast hpv) (by decide : 3 ≠ 0)).trans hgt
    exact (g.smooth_unit hp hl hgd hpgt) ((hp.dvd_mul.mp hpC).resolve_left hpd)
  exact ⟨hco,cube s hs (fun _ _ h => h.trans hsX),
    by rw [hus,hco.gcd_mul_left_cancel,Nat.gcd_eq_left hsX]⟩

theorem smooth_sixth_root (f : Binary) {n j G a d e X h r u : ℕ}
    (D : ColumnData n j G a d e X) (hv : f.Valid) (hd : f.disc=e)
    (ha : 8 ≤ a) (ht : f.d=-(2^a:ℤ)) (hz : (d:ℤ)^2*f.C=3*X)
    (he : e=2^h*3^r*u^6) (hu : Odd u) (hu3 : ¬ 3 ∣ u) :
    ∃ v s : ℕ, u=v*s ∧ u.gcd X=s ∧ 1 < v ∧ v.Coprime X ∧ s^3 ∣ X ∧
      ∃ z : ℤ, (2:ℤ)^a*v^3 ∣ z^3-9*z+6 := by
  have hprim : f.UnitAt u := by
    intro p hp hpu _ hpd
    rw [ht,dvd_neg] at hpd
    have hd2 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpd
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd2)
    exact hu.not_two_dvd_nat (hp2 ▸ hpu)
  have h4 := f.disc_four hd
  rw [he] at h4
  have hm : (2^h*3^r)%4=0 ∨ (2^h*3^r)%4=1 := by
    have := six_mod (k:=2^h*3^r) hu
    omega
  have he' : f.disc=((2^h*3^r:ℕ):ℤ)*u^6 := by rw [hd,he]; push_cast; rfl
  obtain ⟨g,v,s,hg,hgd,hus,hgt,hgC⟩ := f.sixth_scales hv he' hm hu hu3 hprim
  have hv3 : ¬ 3 ∣ v := fun hh => hu3 (hh.trans (by rw [hus]; exact dvd_mul_right _ _))
  have hgt' : g.d= -(2^a:ℤ)*v^3 := by rw [hgt,ht,mul_comm]
  have hv1 : 1 < v := by
    have hv0 : 0 < v := Nat.pos_of_mul_pos_right (hus ▸ hu.pos)
    by_contra! h
    have htv : g.d= -(2^a:ℤ) := by simpa [show v=1 by omega] using hgt'
    exact g.not_smooth hg hgd ha htv rfl
  rw [hgC] at hz
  obtain ⟨hco,hsX,hgcd⟩ := sixth_support D hu hu3 he hus g hgd
    (by rw [hgt]; exact dvd_mul_right _ _) hz
  obtain ⟨l,b,w,hl,hld,hb,hlt⟩ := g.smooth_to_1944 hg hgd hgt' hv3
  obtain ⟨z,hz'⟩ := l.root_1944 hl hld
  refine ⟨v,s,hus,hgcd,hv1,hco,hsX,z,dvd_trans ?_ hz'⟩
  rw [hlt]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow _ hb)) _) (dvd_refl _)

end Erdos699I3.Hessian.Binary

namespace Erdos699I3

/-- For any failed pair, every decomposition as a sixth power times a
number supported at two and three forces an odd prime outside X where
the specified cubic has a root. A common root works modulo the full
cube of the part coprime to X and the retained power of two. -/
theorem i3_smooth_sixth_root {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, Hessian.ColumnData n j (n.gcd j) a d e X ∧ 36 ≤ a ∧ 229 ≤ e ∧
      ∀ h r u : ℕ, e=2^h*3^r*u^6 → Odd u → ¬ 3 ∣ u →
        ∃ v s : ℕ, u=v*s ∧ u.gcd X=s ∧ 1 < v ∧ v.Coprime X ∧ s^3 ∣ X ∧
          ∃ z : ℤ, (2:ℤ)^a*v^3 ∣ z^3-9*z+6 ∧
            ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ u ∧ ¬ p ∣ X ∧ (p:ℤ) ∣ z^3-9*z+6 := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_,hz⟩ :=
    Hessian.associate_with_C m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hcol := Hessian.ColumnData.of_model m hj hjn hg D hd hN he
  rw [← m.gcd]
  refine ⟨a,d,e,m.X,hcol,ha,hl,?_⟩
  intro h r u hx hu hu3
  obtain ⟨v,s,hus,hgcd,hv1,hco,hsX,z,hz'⟩ :=
    f.smooth_sixth_root hcol ⟨ho,h8,hc⟩ hnd (by omega) hf hz hx hu hu3
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd hv1.ne'
  have hpu := hpv.trans (show v ∣ u by rw [hus]; exact dvd_mul_right _ _)
  have hp2 : p ≠ 2 := fun h => hu.not_two_dvd_nat (h ▸ hpu)
  have hp3 : p ≠ 3 := fun h => hu3 (h ▸ hpu)
  have hpX := hp.coprime_iff_not_dvd.mp (hco.of_dvd_left hpv)
  refine ⟨v,s,hus,hgcd,hv1,hco,hsX,z,hz',p,hp,by have := hp.two_le; omega,hpu,hpX,?_⟩
  exact dvd_trans (dvd_mul_of_dvd_right (dvd_pow (show (p:ℤ) ∣ v by exact_mod_cast hpv)
    (by decide : 3 ≠ 0)) _) hz'

end Erdos699I3
