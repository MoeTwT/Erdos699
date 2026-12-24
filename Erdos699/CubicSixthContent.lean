module

public import Erdos699.CubicSixthRoot
public import Erdos699.CubicSixthResidue
public import Erdos699.CubicHessianFloor
import all Erdos699.CubicU1944Rep
import all Erdos699.CubicRepresentatives
import all Erdos699.CubicHessianPrimes
import all Erdos699.CubicHessianSmooth
import all Erdos699.CubicHessianPowers
import all Erdos699.CubicNoSmooth
import all Erdos699.CubicHessian

/-!
# The three-adic content of the marked Hessian

After removing the sixth powers away from six, a discriminant supported
at two and three forces 27 to divide the last Hessian coefficient.
This fixes the normalizing factor at d = 1 and forces 9 to divide X.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem content_1944 {f : Binary} (hf : f.Valid) (hd : f.disc=1944) :
    (27:ℤ) ∣ f.C := by
  obtain ⟨x,y,-,-,hz⟩ := rep1944 hf hd
  exact ⟨x^2-2*x*y+3*y^2,by rw [← hz]; ring⟩

/-- At exponent at least six, an exceptional direction would allow a
sixth-power descent to a smooth form with last Hessian prime to three. -/
private theorem high_content (f : Binary) (hf : f.Valid) {k h s : ℕ}
    (hd : ¬ (3:ℤ) ∣ f.d) (hs : f.disc=(k:ℤ)*3^6)
    (hk : k=2^h*3^s) (hC : 3 ∣ f.C) : (27:ℤ) ∣ f.C := by
  let e := k*81
  have he : 81 ∣ e := dvd_mul_left _ _
  have hdsc : f.disc=(e:ℤ)*3^2 := by rw [hs]; unfold e; push_cast; ring
  have hdu : IsCoprime 3 f.d := coprime_of_prime Nat.prime_three hd
  have hc : 3 ∣ f.c := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [show f.c^2 = f.C+3*(f.b*f.d) by unfold C; ring]
    exact dvd_add hC (dvd_mul_right _ _)
  have hb : 3 ∣ f.b := by
    have h4 : IsCoprime (3:ℤ) 4 := by exact ⟨-1,1,by decide⟩
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    apply h4.dvd_of_dvd_mul_left
    apply hdu.dvd_of_dvd_mul_right
    obtain ⟨c,hc⟩ := hc
    unfold disc at hdsc
    rw [hc] at hdsc
    refine ⟨3*f.b^2*c^2-36*f.a*c^3-9*f.a^2*f.d^2+18*f.a*f.b*c*f.d-3*e,?_⟩
    linear_combination -hdsc
  have ht : ∃ t : ℤ, 3 ∣ f.a+f.d*t^3 := by
    by_cases h : (3:ℤ) ∣ f.a
    · exact ⟨0,by simpa using h⟩
    by_cases h' : (3:ℤ) ∣ f.a+f.d
    · exact ⟨1,by simpa using h'⟩
    have ha' : f.a%3=1 ∨ f.a%3=2 := by omega
    have hd' : f.d%3=1 ∨ f.d%3=2 := by omega
    refine ⟨-1,?_⟩
    norm_num
    rcases ha' with ha'|ha' <;> rcases hd' with hd'|hd' <;> omega
  obtain ⟨t,ht⟩ := ht
  let r := f.change 1 t 0 1
  have hrd : r.d=f.d := by simp [r,change,eval]
  have hra : 3 ∣ r.a := by
    rw [show r.a=f.a+f.d*t^3+f.b*t+f.c*t^2 by simp only [r,change,eval]; ring]
    exact dvd_add (dvd_add ht (hb.mul_right _)) (hc.mul_right _)
  have hrb : 3 ∣ r.b := by
    rw [show r.b=f.b+f.c*(2*t)+3*(f.d*t^2) by simp only [r,change]; ring]
    exact dvd_add (dvd_add hb (hc.mul_right _)) (dvd_mul_right _ _)
  have hrc : 3 ∣ r.c := by
    rw [show r.c=f.c+3*(f.d*t) by simp only [r,change]; ring]
    exact dvd_add hc (dvd_mul_right _ _)
  have hrdsc : r.disc=(e:ℤ)*3^2 := by simp [r,change_disc,hdsc]
  have hd' : IsCoprime 3 r.d := by rwa [hrd]
  have hCeq : r.C=f.C := by simp only [r,C,change,eval]; ring
  have hr6 : r.disc=(k:ℤ)*3^6 := by simp [r,change_disc,hs]
  have ha9 := r.lift_wild hd' hrdsc (by exact_mod_cast he) hra hrb hrc
  obtain ⟨a,ha⟩ := ha9
  obtain ⟨b,hb'⟩ := hrb
  obtain ⟨c,hc'⟩ := hrc
  have hdisc := hr6
  unfold disc at hdisc
  rw [ha,hb',hc'] at hdisc
  have hb3 : 3 ∣ b := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    apply (show IsCoprime (3:ℤ) 4 from ⟨-1,1,by decide⟩).dvd_of_dvd_mul_left
    apply hd'.dvd_of_dvd_mul_right
    refine ⟨b^2*c^2-12*a*c^3-27*a^2*r.d^2+18*a*b*c*r.d-9*k,?_⟩
    linarith only [hdisc]
  obtain ⟨b',hbb⟩ := hb3
  rw [hbb] at hdisc
  have hac : 3 ∣ a*c^3 := by
    apply (show IsCoprime (3:ℤ) 4 from ⟨-1,1,by decide⟩).dvd_of_dvd_mul_left
    refine ⟨b'^2*c^2-4*b'^3*r.d-3*a^2*r.d^2+6*a*b'*c*r.d-k,?_⟩
    linarith only [hdisc]
  rw [← hCeq]
  rcases Int.prime_three.dvd_mul.mp hac with ha3|hc3
  · obtain ⟨a',haa⟩ := ha3
    have ha27 : (3:ℤ)^3 ∣ r.a := ⟨a',by rw [ha,haa]; ring⟩
    have hb9 : (3:ℤ)^2 ∣ r.b := ⟨b',by rw [hb',hbb]; ring⟩
    obtain ⟨g,hg,hgd,-,hgC⟩ := r.remove_tame (f.shift_valid hf t) Int.prime_three
      hr6 ha27 hb9 ⟨c,hc'⟩
    rw [hk] at hgd
    obtain ⟨w,hw⟩ := g.force_three hg hgd
    exact ⟨w,by rw [hgC,hw]; ring⟩
  · obtain ⟨c',hcc⟩ := Int.prime_three.dvd_of_dvd_pow hc3
    exact ⟨3*c'^2-b'*r.d,by unfold C; rw [hc',hcc,hb',hbb]; ring⟩

theorem smooth_content (f : Binary) {h s : ℕ} (hv : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) (ht : ¬ (3:ℤ) ∣ f.d) : (27:ℤ) ∣ f.C := by
  obtain ⟨hh,⟨r,hr⟩,hs,-⟩ := f.smooth hv ht hd
  let k := r-1
  have heq : h=3+2*k := by unfold k; omega
  have hd' : f.disc=((2^3*3^s:ℕ):ℤ)*((2^k:ℕ):ℤ)^2 := by
    rw [hd,heq,pow_add,mul_comm 2 k,pow_mul]
    push_cast
    ring
  have hco : IsCoprime ((2^k:ℕ):ℤ) f.C := by
    push_cast
    exact (f.coprime_two hv.1 hv.2.1).pow_left
  have hm : (2^3*3^s)%4=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 4 ∣ 2^3) _)
  obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgC⟩ :=
    f.descend (by positivity) hd' (.inl hm) hco hv.1 hv.2.1 hv.2.2
  rw [← hgC]
  have hg : g.Valid := ⟨hgc,hg8,hgn⟩
  by_cases hs5 : s=5
  · exact content_1944 hg (by rw [hs5] at hgd; norm_num at hgd; exact hgd)
  have hu3 : ¬ (3:ℤ) ∣ g.d := by
    rw [hgt]
    intro h
    exact (by decide : ¬ (3:ℤ) ∣ 2)
      (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp h).resolve_right ht))
  have h6 : s=s-6+6 := by omega
  have h6' : g.disc=((2^3*3^(s-6):ℕ):ℤ)*3^6 := by
    conv_lhs => rw [hgd,h6,pow_add]
    push_cast
    ring
  exact g.high_content hg hu3 h6' rfl (g.force_three hg hgd)

theorem sixth_content (f : Binary) {a e h r u : ℕ}
    (hv : f.Valid) (hd : f.disc=e) (ht : f.d=-(2^a:ℤ))
    (he : e=2^h*3^r*u^6) (hu : Odd u) (hu3 : ¬ 3 ∣ u) : (27:ℤ) ∣ f.C := by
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
  rw [hgC]
  exact dvd_mul_of_dvd_right (g.smooth_content hg hgd (tail_unit hgt' hv3)) _

end Erdos699I3.Hessian.Binary

namespace Erdos699I3

/-- The reduced row is a power of two. The marked coordinate is divisible
by nine, and the middle gcd is prime to three. -/
theorem i3_sixth_content {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, Hessian.ColumnData n j (n.gcd j) a d e X ∧ 36 ≤ a ∧ 1509 ≤ e ∧
      Hessian.AvoidsFamilies e ∧
      ∀ h r u : ℕ, e=2^h*3^r*u^6 → Odd u → ¬ 3 ∣ u →
        d=1 ∧ 9 ∣ X ∧ 3 ∣ j*(n-j) ∧ ¬ 3 ∣ ((n-2)/2).gcd (j-1) ∧
        (r%6=1 → (a+(h-3)/2)%3=1) ∧
        ∃ v s : ℕ, u=v*s ∧ u.gcd X=s ∧ 1 < v ∧ v.Coprime X ∧ s^3 ∣ X ∧
          ∃ z : ℤ, (2:ℤ)^a*v^3 ∣ z^3-9*z+6 := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,-,-,-,-,-,hfamilies,hz⟩ :=
    Hessian.associate_floor m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf,dvd_neg]
    exact pow_dvd_pow _ (show 3 ≤ a by omega)
  have hcol := Hessian.ColumnData.of_model m hj hjn hg D hd hN he
  rw [← m.gcd]
  refine ⟨a,d,e,m.X,hcol,ha,hl,hfamilies,?_⟩
  intro h r u hx hu hu3
  have h27 := f.sixth_content ⟨ho,h8,hc⟩ hnd hf hx hu hu3
  have h9 : 9 ∣ m.X := by
    have := dvd_mul_of_dvd_right h27 ((d:ℤ)^2)
    omega
  have hprod : 3 ∣ j*(n-j) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    rw [← mul_assoc,hcol.left]
    exact dvd_mul_of_dvd_right h9 _
  have hB : ¬ 3 ∣ ((n-2)/2).gcd (j-1) := by
    intro hb
    have hbn := hb.trans (Nat.gcd_dvd_left _ _)
    have hbj := hb.trans (Nat.gcd_dvd_right _ _)
    have h4 := (i3_constraints hj hjn hg).1
    rcases Nat.prime_three.dvd_mul.mp hprod with h|h <;> omega
  refine ⟨?_,h9,hprod,hB,f.sixth_residue ⟨ho,h8,hc⟩ hnd hf hx hu hu3,
    f.smooth_sixth_root hcol ⟨ho,h8,hc⟩ hnd (by omega) hf hz hx hu hu3⟩
  rcases hd with hd|hd
  · exact hd
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k:=0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hj3 := Hessian.unit_col m.row m.gcd (by omega) h0
    (show 3 ∣ m.N by rw [hN,hd]; exact dvd_mul_right _ _)
  have hn3 : 3 ∣ n := by rw [m.row,hN,hd]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases Nat.prime_three.dvd_mul.mp hprod with h|h <;> omega

end Erdos699I3
