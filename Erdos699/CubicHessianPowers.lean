module

public import Erdos699.CubicHessianSmooth

/-!
# Removing all sixth powers away from two and three

The last Hessian coefficient need not be coprime to the removed factor.
The conclusion for discriminants supported on {2,3} extends to their
products with arbitrary sixth powers coprime to 6.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem lift_tame (f : Binary) {p e : ℤ} (hp : Prime p)
    (h3 : IsCoprime p 3) (h2 : IsCoprime p 2) (hd : IsCoprime p f.d)
    (hdsc : f.disc = e*p^6) (ha : p ∣ f.a) (hb : p ∣ f.b) (hc : p^2 ∣ f.c) :
    p^3 ∣ f.a ∧ p^2 ∣ f.b := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  have h27 : IsCoprime p 27 := h3.pow_right (n := 3)
  have h4 : IsCoprime p 4 := h2.pow_right (n := 2)
  unfold disc at hdsc
  rw [ha,hb,hc] at hdsc
  have ha' : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n := 2)
    apply h27.dvd_of_dvd_mul_left
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨p^3*b^2*c^2-4*p^4*a*c^3-4*b^3*f.d+18*p*a*b*c*f.d-p^3*e,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination -hdsc
  obtain ⟨a',ha'⟩ := ha'
  rw [ha'] at hdsc
  have hb' : p ∣ b := by
    apply hp.dvd_of_dvd_pow (n := 3)
    apply h4.dvd_of_dvd_mul_left
    apply hd.dvd_of_dvd_mul_right
    refine ⟨p^2*b^2*c^2-4*p^4*a'*c^3-27*a'^2*f.d^2+18*p*a'*b*c*f.d-p^2*e,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    linear_combination -hdsc
  obtain ⟨b',hb'⟩ := hb'
  rw [hb'] at hdsc
  have ha'' : p ∣ a' := by
    apply hp.dvd_of_dvd_pow (n := 2)
    apply h27.dvd_of_dvd_mul_left
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨p^3*b'^2*c^2-4*p^3*a'*c^3-4*p*b'^3*f.d+18*p*a'*b'*c*f.d-p*e,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 4 hp.ne_zero)
    linear_combination -hdsc
  obtain ⟨a'',ha''⟩ := ha''
  exact ⟨⟨a'',by rw [ha,ha',ha'']; ring⟩,⟨b',by rw [hb,hb']; ring⟩⟩

private theorem remove_tame (f : Binary) (hf : f.Valid) {p e : ℤ} (hp : Prime p)
    (hs : f.disc=e*p^6) (ha : p^3 ∣ f.a) (hb : p^2 ∣ f.b) (hc : p ∣ f.c) :
    ∃ g : Binary, g.Valid ∧ g.disc=e ∧ g.d=f.d ∧ f.C=p^2*g.C := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  let g : Binary := ⟨a,b,c,f.d⟩
  have hco := hf.1
  rw [hc] at hco
  refine ⟨g,⟨(Int.odd_mul.mp hco).2,hf.2.1,?_⟩,?_,rfl,?_⟩
  · intro u v h hv
    apply hf.2.2 u (p*v) (h.imp_right (mul_ne_zero hp.ne_zero))
    simp only [eval,g,ha,hb,hc] at hv ⊢
    linear_combination p^3*hv
  · apply mul_right_cancel₀ (pow_ne_zero 6 hp.ne_zero)
    rw [← hs]
    simp only [disc,g,ha,hb,hc]
    ring
  · simp only [C,g,hb,hc]
    ring

private theorem tame (f : Binary) (hf : f.Valid) {p e : ℤ} (hp : Prime p)
    (h3 : IsCoprime p 3) (h2 : IsCoprime p 2) (hd : IsCoprime p f.d)
    (hdsc : f.disc = e*p^6) (hC : p ∣ f.C) :
    ∃ g : Binary, g.Valid ∧ g.disc=e ∧ g.d=f.d ∧ f.C=p^2*g.C := by
  obtain ⟨u,v,huv⟩ := (h3.mul_right hd).pow_left (m := 2)
  let t := -v*f.c
  let r := f.change 1 t 0 1
  have hrd : r.d=f.d := by simp [r,change,eval]
  have hrc : p^2 ∣ r.c := by
    refine ⟨u*f.c,?_⟩
    simp only [r,change,t]
    linear_combination -f.c*huv
  have hrc1 : p ∣ r.c := (dvd_pow (dvd_refl p) (by decide : 2 ≠ 0)).trans hrc
  have hrdsc : r.disc=e*p^6 := by simp [r,change_disc,hdsc]
  have hrC : r.C=f.C := by simp only [r,C,change,eval]; ring
  have hrB : p ∣ r.B := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show r.B^2=4*r.A*r.C-3*(e*p^6) by rw [← hrdsc]; linarith only [r.det],hrC]
    exact dvd_sub (hC.mul_left _) (((dvd_pow (dvd_refl p)
      (by decide : 6 ≠ 0)).mul_left _).mul_left _)
  have hd' : IsCoprime p r.d := by rwa [hrd]
  have hb : p ∣ r.b := by
    apply h3.dvd_of_dvd_mul_left
    apply hd'.dvd_of_dvd_mul_right
    rw [show 3*r.b*r.d=r.c^2-r.C by unfold C; ring,hrC]
    exact dvd_sub (dvd_pow hrc1 (by decide : 2 ≠ 0)) hC
  have ha : p ∣ r.a := by
    have h9 : IsCoprime p 9 := h3.pow_right (n := 2)
    apply h9.dvd_of_dvd_mul_left
    apply hd'.dvd_of_dvd_mul_right
    rw [show 9*r.a*r.d=r.b*r.c-r.B by unfold B; ring]
    exact dvd_sub (hb.mul_right _) hrB
  have hv : r.Valid := by
    refine ⟨?_,by rw [hrd]; exact hf.2.1,f.change_nonzero hf.2.2 (by ring)⟩
    obtain ⟨c,hc⟩ := hf.1
    obtain ⟨d,hd⟩ := hf.2.1
    exact ⟨c+12*d*t,by simp only [r,change,hc,hd]; ring⟩
  obtain ⟨ha',hb'⟩ := r.lift_tame hp h3 h2 hd' hrdsc ha hb hrc
  obtain ⟨g,hg,hgd,hgt,hgC⟩ := r.remove_tame hv hp hrdsc ha' hb' hrc1
  exact ⟨g,hg,hgd,hgt.trans hrd,hrC.symm.trans hgC⟩

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p:ℤ) ∣ a) :
    IsCoprime (p:ℤ) a := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact ha (Int.natAbs_dvd_natAbs.mp h)

private theorem six_mod {k t : ℕ} (ho : Odd t) : k*t^6%8=k%8 := by
  rw [show t^6=(t^3)^2 by ring,Nat.mul_mod,Cover.odd_square (ho.pow (n := 3)),mul_one,Nat.mod_mod]

/-- This hypothesis is automatic when the last coefficient is a signed
power of two and w is odd. It is stable under the recursive descent. -/
def UnitAt (f : Binary) (w : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ w → (p:ℤ) ∣ f.C → ¬ (p:ℤ) ∣ f.d

theorem sixth {k w : ℕ} (f : Binary) (hf : f.Valid) (hu : ¬ 3 ∣ f.d)
    (hd : f.disc=(k:ℤ)*w^6) (hm : k%4=0 ∨ k%4=1)
    (hw : Odd w) (hw3 : ¬ 3 ∣ w) (hprim : f.UnitAt w) :
    ∃ g : Binary, g.Valid ∧ ¬ 3 ∣ g.d ∧ g.disc=k := by
  induction w using Nat.strong_induction_on generalizing f with
  | ind w ih =>
    by_cases h1 : w=1
    · rw [h1] at hd
      exact ⟨f,hf,hu,by simpa using hd⟩
    obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd h1
    have hp2 : p ≠ 2 := by
      intro h
      subst p
      exact hw.not_two_dvd_nat hpw
    have hp3 : p ≠ 3 := by intro h; subst p; exact hw3 hpw
    have h2 : IsCoprime (p:ℤ) 2 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2))
    have h3 : IsCoprime (p:ℤ) 3 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact hp.coprime_iff_not_dvd.mpr (fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    have hpi := Nat.prime_iff_prime_int.mp hp
    obtain ⟨t,ht⟩ := hpw
    have htw : t < w := by
      rw [ht]
      exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left (ht ▸ hw.pos)) hp.one_lt
    have htd : t ∣ w := by rw [ht]; exact dvd_mul_left _ _
    have hto : Odd t := (Nat.odd_mul.mp (ht ▸ hw)).2
    have ht3 : ¬ 3 ∣ t := fun h => hw3 (h.trans htd)
    have he : f.disc=((k*t^6:ℕ):ℤ)*(p:ℤ)^6 := by rw [hd,ht]; push_cast; ring
    by_cases hC : (p:ℤ) ∣ f.C
    · have hdp := coprime_prime hp (hprim p hp (by rw [ht]; exact dvd_mul_right _ _) hC)
      obtain ⟨g,hg,hgd,hgt,hgC⟩ := f.tame hf hpi h3 h2 hdp he hC
      push_cast at hgd
      apply ih t htw g hg (by rwa [hgt]) hgd hto ht3
      intro q hq hqt hqc
      rw [hgt]
      apply hprim q hq (hqt.trans htd)
      rw [hgC]
      exact hqc.mul_left _
    have hc : IsCoprime ((p^3:ℕ):ℤ) f.C := by push_cast; exact (coprime_prime hp hC).pow_left
    have he' : f.disc=((k*t^6:ℕ):ℤ)*((p^3:ℕ):ℤ)^2 := by rw [he]; push_cast; ring
    have hm' : k*t^6%4=0 ∨ k*t^6%4=1 := by have := six_mod (k:=k) hto; omega
    obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgC⟩ := f.descend (pow_pos hp.pos 3) he' hm' hc
      hf.1 hf.2.1 hf.2.2
    push_cast at hgt hgd
    have hgu : ¬ 3 ∣ g.d := by
      rw [hgt]
      intro hh
      have h := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp hh).resolve_right hu)
      exact hw3 ((show 3 ∣ p by exact_mod_cast h).trans (by rw [ht]; exact dvd_mul_right _ _))
    apply ih t htw g ⟨hgc,hg8,hgn⟩ hgu hgd hto ht3
    intro q hq hqt hqc hqd
    rw [hgC] at hqc
    rw [hgt] at hqd
    have hqi := Nat.prime_iff_prime_int.mp hq
    have hqp := hqi.dvd_of_dvd_pow ((hqi.dvd_mul.mp hqd).resolve_right
      (hprim q hq (hqt.trans htd) hqc))
    have hqe := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp)
    exact hC (hqe ▸ hqc)

private theorem disc_four (f : Binary) {e : ℕ} (hd : f.disc=e) :
    e%4=0 ∨ e%4=1 := by
  have hh := f.det
  rw [hd,mul_assoc 4] at hh
  rcases Int.even_or_odd f.B with ⟨b,hb⟩|⟨b,hb⟩
  · have h : (4:ℤ) ∣ f.B^2 := ⟨b^2,by rw [hb]; ring⟩
    omega
  · have h : (4:ℤ) ∣ f.B^2-1 := ⟨b^2+b,by rw [hb]; ring⟩
    omega

theorem sixth_constraints {k w a : ℕ} (f : Binary) (hf : f.Valid) (ht : f.d=-(2^a:ℤ))
    (hk : 0 < k) (hd : f.disc=(k:ℤ)*w^6) (hw : Odd w) (hw3 : ¬ 3 ∣ w) :
    Witness k ∧ (∀ v b : ℕ, Odd v → k=2^b*v → 71 ≤ v) ∧
      ∀ h s : ℕ, k=2^h*3^s → 3 ≤ h ∧ Odd h ∧ 5 ≤ s ∧ (s%6=1 ∨ s%6=5) := by
  have hu : ¬ 3 ∣ f.d := by
    rw [ht,dvd_neg]
    exact fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)
  have hprim : f.UnitAt w := by
    intro p hp hpw _ hd'
    rw [ht,dvd_neg] at hd'
    have hd2 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd'
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd2)
    exact hw.not_two_dvd_nat (hp2 ▸ hpw)
  have hm0 := f.disc_four (show f.disc=((k*w^6:ℕ):ℤ) by rw [hd]; push_cast; rfl)
  have hsm := six_mod (k:=k) hw
  have hm : k%4=0 ∨ k%4=1 := by omega
  obtain ⟨g,hg,hgu,hgd⟩ := f.sixth hf hu hd hm hw hw3 hprim
  refine ⟨g.witness hk hgd hg.1 hg.2.1 hg.2.2,g.odd_bound hgd hm hg.1 hg.2.1 hg.2.2,?_⟩
  intro h s hs
  exact g.smooth hg hgu (hgd.trans (by rw [hs]))

end Erdos699I3.Hessian.Binary

namespace Erdos699I3

/-- The restrictions remain valid after removing an arbitrary sixth
power coprime to six. Both the integer C and the cubic discriminant e
are linked to the coordinates of the actual pair. -/
theorem i3_hessian_sixth {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧ d^4*e=C ∧
      ∀ k w : ℕ, e=k*w^6 → Odd w → ¬ 3 ∣ w →
        Hessian.Witness k ∧ (∀ v b : ℕ, Odd v → k=2^b*v → 71 ≤ v) ∧
          ∀ h s : ℕ, k=2^h*3^s → 3 ≤ h ∧ Odd h ∧ 5 ≤ s ∧ (s%6=1 ∨ s%6=5) := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,?_⟩
  intro k w hkw hw hw3
  have hk := Nat.pos_of_mul_pos_right (show 0 < k*w^6 by omega)
  have hd' : f.disc=(k:ℤ)*w^6 := by rw [hnd,hkw]; push_cast; rfl
  exact f.sixth_constraints ⟨ho,h8,hc⟩ hf hk hd' hw hw3

end Erdos699I3
