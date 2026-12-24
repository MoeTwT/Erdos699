module

public import Erdos699.CubicHessianDescent

/-!
# Removing odd prime squares from a binary cubic discriminant

For primes greater than three, a cube in the discriminant forces
a removable square or a common factor of the four coefficients.
At three the same implication holds for the sixth power.
The iteration below does not assume primitivity of the input form.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace Binary

def Valid (f : Binary) : Prop := Odd f.c ∧ 8 ∣ f.d ∧ f.Nonzero

private theorem coprime_of_prime {p : ℕ} (hp : p.Prime) {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    IsCoprime (p : ℤ) z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  exact h (Int.natAbs_dvd_natAbs.mp he)

private theorem coprime_three {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    IsCoprime (p : ℤ) 3 := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact (Nat.not_le.mpr hl) (Nat.le_of_dvd (by decide : 0 < 3) h)

private theorem coprime_two_prime {p : ℕ} (hp : p.Prime) (hl : 2 < p) :
    IsCoprime (p : ℤ) 2 := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact (Nat.not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide : 0 < 2) h)

private theorem shear_valid (f : Binary) (hf : f.Valid) (z : ℤ) :
    (f.change 1 0 (8*z) 1).Valid := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩,hn⟩ := hf
  refine ⟨?_,?_,f.change_nonzero hn (by ring)⟩
  · exact ⟨96*f.a*z^2+8*f.b*z+c,by simp only [change,hc]; ring⟩
  · exact ⟨64*f.a*z^3+8*f.b*z^2+f.c*z+d,by simp only [change,eval,hd]; ring⟩

private theorem shear_disc (f : Binary) (z : ℤ) :
    (f.change 1 0 (8*z) 1).disc = f.disc := by simp [change_disc]

private theorem shift_valid (f : Binary) (hf : f.Valid) (t : ℤ) :
    (f.change 1 t 0 1).Valid := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩,hn⟩ := hf
  refine ⟨?_,?_,f.change_nonzero hn (by ring)⟩
  · exact ⟨c+12*d*t,by simp only [change,hc,hd]; ring⟩
  · simpa [change,eval] using (show 8 ∣ f.d from ⟨_,hd⟩)

private theorem remove_one (f : Binary) {w e : ℤ} (hw : w ≠ 0)
    (hd : f.disc = e*w^2) (hf : f.Valid) (ha : w^2 ∣ f.a) (hb : w ∣ f.b) :
    ∃ g : Binary, g.Valid ∧ g.disc = e ∧ g.d = w*f.d := by
  obtain ⟨hc,h8,hn⟩ := hf
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let g : Binary := ⟨a,b,f.c,w*f.d⟩
  refine ⟨g,⟨hc,h8.mul_left _,?_⟩,?_,rfl⟩
  · intro u v h hv
    apply hn u (w*v) (h.imp_right (mul_ne_zero hw))
    simp only [eval,g,ha,hb] at hv ⊢
    linear_combination w^2*hv
  · apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    rw [← hd]
    simp only [disc,g,ha,hb]
    ring

private theorem lift_triple (f : Binary) {p e : ℤ} (hp : Prime p)
    (h3 : IsCoprime p 3) (hd : IsCoprime p f.d)
    (hdsc : f.disc = e*p^2) (he : p ∣ e)
    (ha : p ∣ f.a) (hb : p ∣ f.b) (hc : p ∣ f.c) : p^2 ∣ f.a := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨r,he⟩ := he
  have hh : p ∣ 27*a^2*f.d^2 := by
    refine ⟨p*b^2*c^2-4*p*a*c^3-4*b^3*f.d+18*a*b*c*f.d-r,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    unfold disc at hdsc
    rw [ha,hb,hc,he] at hdsc
    linear_combination -hdsc
  have h27 : IsCoprime p 27 := h3.pow_right (n := 3)
  have hpa := hp.dvd_of_dvd_pow (h27.dvd_of_dvd_mul_left
    ((hd.pow_right (n := 2)).dvd_of_dvd_mul_right hh))
  rw [ha,sq]
  exact mul_dvd_mul (dvd_refl _) hpa

private theorem triple (f : Binary) (hf : f.Valid) {p e : ℤ} (hp : Prime p)
    (h3 : IsCoprime p 3) (hd : IsCoprime p f.d)
    (hdsc : f.disc = e*p^2) (he : p ∣ e) (hC : p ∣ f.C) :
    ∃ g : Binary, g.Valid ∧ g.disc = e := by
  obtain ⟨u,v,huv⟩ := h3.mul_right hd
  let t := -v*f.c
  let r := f.change 1 t 0 1
  have hrd : r.d=f.d := by simp [r,change,eval]
  have hrc : p ∣ r.c := by
    refine ⟨u*f.c,?_⟩
    simp only [r,change,t]
    linear_combination -f.c*huv
  have hrdsc : r.disc=e*p^2 := by simp [r,change_disc,hdsc]
  have hrC : p ∣ r.C := by rwa [show r.C=f.C by simp only [r,C,change,eval]; ring]
  have hrB : p ∣ r.B := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show r.B^2=4*r.A*r.C-3*(e*p^2) by rw [← hrdsc]; linarith only [r.det]]
    exact dvd_sub (hrC.mul_left _) ((he.mul_right _).mul_left _)
  have hd' : IsCoprime p r.d := hrd.symm ▸ hd
  have hb : p ∣ r.b := by
    apply h3.dvd_of_dvd_mul_left
    apply hd'.dvd_of_dvd_mul_right
    rw [show 3*r.b*r.d=r.c^2-r.C by unfold C; ring]
    exact dvd_sub (dvd_pow hrc (by decide : 2 ≠ 0)) hrC
  have ha : p ∣ r.a := by
    have h9 : IsCoprime p 9 := h3.pow_right (n := 2)
    apply h9.dvd_of_dvd_mul_left
    apply hd'.dvd_of_dvd_mul_right
    rw [show 9*r.a*r.d=r.b*r.c-r.B by unfold B; ring]
    exact dvd_sub (hb.mul_right _) hrB
  obtain ⟨g,hg,hgd,-⟩ := r.remove_one hp.ne_zero hrdsc (f.shift_valid hf t)
    (r.lift_triple hp h3 hd' hrdsc he ha hb hrc) hb
  exact ⟨g,hg,hgd⟩


private theorem lift_wild (f : Binary) {e : ℤ} (hd : IsCoprime 3 f.d)
    (hdsc : f.disc = e*3^2) (he : 81 ∣ e)
    (ha : 3 ∣ f.a) (hb : 3 ∣ f.b) (hc : 3 ∣ f.c) : 3^2 ∣ f.a := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨r,he⟩ := he
  unfold disc at hdsc
  rw [ha,hb,hc,he] at hdsc
  have h4 : IsCoprime (3:ℤ) 4 := by exact ⟨-1,1,by decide⟩
  have hb' : (3:ℤ) ∣ b := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    apply h4.dvd_of_dvd_mul_left
    apply hd.dvd_of_dvd_mul_right
    refine ⟨b^2*c^2-4*a*c^3-3*a^2*f.d^2+6*a*b*c*f.d-9*r,?_⟩
    linarith only [hdsc]
  obtain ⟨b',hb'⟩ := hb'
  rw [hb'] at hdsc
  have hac : (3:ℤ) ∣ a*c^3 := by
    apply h4.dvd_of_dvd_mul_left
    refine ⟨3*b'^2*c^2-12*b'^3*f.d-a^2*f.d^2+6*a*b'*c*f.d-3*r,?_⟩
    linarith only [hdsc]
  have ha' : (3:ℤ) ∣ a := by
    rcases Int.prime_three.dvd_mul.mp hac with h|h
    · exact h
    obtain ⟨c',hc'⟩ := Int.prime_three.dvd_of_dvd_pow h
    rw [hc'] at hdsc
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨9*b'^2*c'^2-12*a*c'^3-4*b'^3*f.d+6*a*b'*c'*f.d-r,?_⟩
    linarith only [hdsc]
  rw [ha,sq]
  exact mul_dvd_mul (dvd_refl _) ha'

private theorem wild (f : Binary) (hf : f.Valid) {e : ℕ} (hd : ¬ (3:ℤ) ∣ f.d)
    (hdsc : f.disc = (e:ℤ)*3^2) (he : 81 ∣ e) (hC : 3 ∣ f.C) :
    ∃ g : Binary, g.Valid ∧ g.disc = e ∧ g.d = 3*f.d := by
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
  obtain ⟨g,hg,hgd,hgt⟩ := r.remove_one (by decide : (3:ℤ) ≠ 0) hrdsc (f.shift_valid hf t)
    (r.lift_wild hd' hrdsc (by exact_mod_cast he) hra hrb hrc) hrb
  exact ⟨g,hg,hgd,by rwa [hrd] at hgt⟩

private theorem unit_case (f : Binary) (hf : f.Valid) {p e : ℕ} (hp : p.Prime)
    (hl : 2 < p) (hd : ¬ (p:ℤ) ∣ f.d ∨ ¬ (p:ℤ) ∣ f.C)
    (hdsc : f.disc = (e:ℤ)*p^2) (he : p ∣ e) (he3 : p=3 → 81 ∣ e) (hm : e%4=0 ∨ e%4=1) :
    ∃ g : Binary, g.Valid ∧ g.disc = e := by
  by_cases hC : (p:ℤ) ∣ f.C
  · have hnd := hd.resolve_right (not_not.mpr hC)
    by_cases hp3 : p=3
    · subst p
      obtain ⟨g,hg,hgd,-⟩ := f.wild hf hnd hdsc (he3 rfl) hC
      exact ⟨g,hg,hgd⟩
    exact f.triple hf (Nat.prime_iff_prime_int.mp hp) (coprime_three hp (by omega))
      (coprime_of_prime hp hnd) hdsc (by exact_mod_cast he) hC
  obtain ⟨g,hg,hc,h8,hn,_⟩ := f.descend hp.pos hdsc hm
    (coprime_of_prime hp hC) hf.1 hf.2.1 hf.2.2
  exact ⟨g,⟨hc,h8,hn⟩,hg⟩

private theorem scaled_case (f : Binary) (hf : f.Valid) {p e : ℤ} (hp : Prime p)
    (h2 : IsCoprime p 2) (hdsc : f.disc = e*p^2)
    (ha : p ∣ f.a) (hb : p ∣ f.b) (hc : p ∣ f.c) (hd : p ∣ f.d) :
    ∃ g : Binary, g.Valid ∧ e=p^2*g.disc := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  let g : Binary := ⟨a,b,c,d⟩
  have hfg : f=g.scale p := by
    cases f
    simp only [g,scale,Binary.mk.injEq] at *
    exact ⟨ha,hb,hc,hd⟩
  rw [hfg] at hdsc hf
  rw [scale_disc] at hdsc
  obtain ⟨ho,h8,hn⟩ := hf
  change Odd (p*g.c) at ho
  change 8 ∣ p*g.d at h8
  have ht : IsCoprime 8 p := h2.symm.pow_left (m := 3)
  refine ⟨g,⟨(Int.odd_mul.mp ho).2,ht.dvd_of_dvd_mul_left h8,?_⟩,?_⟩
  · intro u v h hc'
    apply hn u v h
    rw [scale_eval,hc',mul_zero]
  · apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination -hdsc

theorem step (f : Binary) (hf : f.Valid) {p e : ℕ} (hp : p.Prime)
    (hl : 2 < p) (hdsc : f.disc = (e:ℤ)*p^2) (he : p ∣ e) (he3 : p=3 → 81 ∣ e) (hm : e%4=0 ∨ e%4=1) :
    (∃ g : Binary, g.Valid ∧ g.disc = e) ∨
    ∃ g : Binary, g.Valid ∧ (e:ℤ)=(p:ℤ)^2*g.disc := by
  by_cases hh : ¬ (p:ℤ) ∣ f.d ∨ ¬ (p:ℤ) ∣ f.C
  · exact Or.inl (f.unit_case hf hp hl hh hdsc he he3 hm)
  push Not at hh
  obtain ⟨hd,hC⟩ := hh
  have hup : ∀ z : ℤ, ¬ (p:ℤ) ∣ (f.change 1 0 (8*z) 1).d →
      ∃ g : Binary, g.Valid ∧ g.disc = e := by
    intro z hz
    exact (f.change 1 0 (8*z) 1).unit_case (f.shear_valid hf z) hp hl (Or.inl hz)
      ((f.shear_disc z).trans hdsc) he he3 hm
  by_cases hpos : (p:ℤ) ∣ (f.change 1 0 (8*1) 1).d
  · by_cases hneg : (p:ℤ) ∣ (f.change 1 0 (8*(-1)) 1).d
    · have hpi := Nat.prime_iff_prime_int.mp hp
      have h2 := coprime_two_prime hp hl
      have hc : (p:ℤ) ∣ f.c := by
        apply hpi.dvd_of_dvd_pow (n := 2)
        rw [show f.c^2=f.C+3*f.b*f.d by unfold C; ring]
        exact dvd_add hC (hd.mul_left _)
      have ha : (p:ℤ) ∣ f.a := by
        apply (h2.pow_right (n := 10)).dvd_of_dvd_mul_left
        have h := dvd_sub (dvd_sub hpos hneg) (hc.mul_left 16)
        convert h using 1
        simp only [change,eval]
        ring
      have hb : (p:ℤ) ∣ f.b := by
        apply (h2.pow_right (n := 7)).dvd_of_dvd_mul_left
        have h := dvd_sub (dvd_add hpos hneg) (hd.mul_left 2)
        convert h using 1
        simp only [change,eval]
        ring
      exact Or.inr (f.scaled_case hf hpi h2 hdsc ha hb hc hd)
    · exact Or.inl (hup (-1) hneg)
  · exact Or.inl (hup 1 hpos)

end Binary

/-- Every prime in w is odd and remains in k. At three, four powers must remain. -/
def Retained (w k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ w → 2 < p ∧ p ∣ k ∧ (p=3 → 81 ∣ k)

/-- This condition is monotone under multiplication by odd squares. -/
def Bounds (k : ℕ) : Prop := 229 ≤ k ∧ (8 ∣ k → 568 ≤ k) ∧
  (k%8=1 → 961 ≤ k) ∧ ∀ v h : ℕ, Odd v → k=2^h*v → 71 ≤ v

private theorem square_mod {k p : ℕ} (hp : Odd p) : k*p^2%8=k%8 := by
  rw [Nat.mul_mod,Cover.odd_square hp,mul_one,Nat.mod_mod]

theorem Bounds.mul_square {k p : ℕ} (h : Bounds k) (hp : Odd p) : Bounds (k*p^2) := by
  obtain ⟨hk,h8,h1,hodd⟩ := h
  have hle : k ≤ k*p^2 := Nat.le_mul_of_pos_right k (pow_pos hp.pos 2)
  have hm := square_mod (k := k) hp
  refine ⟨by omega,fun he => le_trans (h8 (by omega)) hle,
    fun he => le_trans (h1 (by omega)) hle,?_⟩
  intro v r hv he
  have hd : 2^r ∣ k := by
    apply (((Nat.coprime_two_left.mpr hp).pow_left r).pow_right 2).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨a,ha⟩ := hd
  have hv' : a*p^2=v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity)
    rw [← mul_assoc,← ha,he]
  rw [← hv'] at hv
  exact (hodd a r (Nat.odd_mul.mp hv).1 ha).trans
    (hv' ▸ Nat.le_mul_of_pos_right a (pow_pos hp.pos 2))

theorem Retained.odd {w k : ℕ} (hr : Retained w k) : Odd w := by
  rcases Nat.even_or_odd w with h|h
  · have := (hr 2 Nat.prime_two (even_iff_two_dvd.mp h)).1
    omega
  exact h

theorem Retained.dvd {w k t : ℕ} (hr : Retained w k) (ht : t ∣ w) : Retained t k :=
  fun p hp hd => hr p hp (hd.trans ht)

private theorem retained_cancel {t k p : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t)
    (hr : Retained t (k*p^2)) : Retained t k := by
  intro q hq hqt
  obtain ⟨hl,hqk,hq3⟩ := hr q hq hqt
  have hco : q.Coprime p := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have he : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    exact hpt (he ▸ hqt)
  refine ⟨hl,(hco.pow_right 2).dvd_of_dvd_mul_right hqk,?_⟩
  intro he
  subst q
  exact ((hco.pow_left 4).pow_right 2).dvd_of_dvd_mul_right (hq3 rfl)

/-- Every odd prime power of exponent at least three loses a square
unless that prime is 3, in which case exponent six suffices.
All lower bounds are for the remaining integer. -/
theorem Binary.cube_bounds {w k : ℕ} (f : Binary) (hf : f.Valid)
    (hd : f.disc = (k:ℤ)*w^2) (hk : 0 < k)
    (hm : k%8=0 ∨ k%8=1 ∨ k%8=5) (hr : Retained w k) : Bounds k := by
  induction w using Nat.strong_induction_on generalizing f k with
  | ind w ih =>
    by_cases hw : w=1
    · subst w
      simp only [Nat.cast_one,one_pow,mul_one] at hd
      have v := f.witness hk hd hf.1 hf.2.1 hf.2.2
      obtain ⟨h229,h568⟩ := v.bounds hm
      exact ⟨h229,h568,v.split_bound,f.odd_bound hd (by omega) hf.1 hf.2.1 hf.2.2⟩
    obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw
    obtain ⟨hl,hpk,hp3⟩ := hr p hp hpw
    obtain ⟨t,ht⟩ := hpw
    have hw0 := hr.odd.pos
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hw0)
    have htw : t < w := by rw [ht]; exact lt_mul_of_one_lt_left ht0 hp.one_lt
    have hrt : Retained t k := hr.dvd (by rw [ht]; exact dvd_mul_left _ _)
    have htm := square_mod (k := k) hrt.odd
    have hstep : f.disc=((k*t^2:ℕ):ℤ)*p^2 := by rw [hd,ht]; push_cast; ring
    have hp0 : (p:ℤ) ≠ 0 := by omega
    rcases f.step hf hp hl hstep (hpk.mul_right _) (fun h => (hp3 h).mul_right _) (by omega) with ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
    · push_cast at hgd
      exact ih t htw g hg hgd hk hm hrt
    by_cases hpt : p ∣ t
    · obtain ⟨s,hs⟩ := hpt
      have hst : s ∣ t := by rw [hs]; exact dvd_mul_left _ _
      have hd' : g.disc=(k:ℤ)*s^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        rw [← hgd,hs]
        push_cast
        ring
      exact ih s (lt_of_le_of_lt (Nat.le_of_dvd ht0 hst) htw) g hg hd' hk hm (hrt.dvd hst)
    have hp2 : p^2 ∣ k := by
      apply (((hp.coprime_iff_not_dvd.mpr hpt).pow_left 2).pow_right 2).dvd_of_dvd_mul_right
      have hh : (p:ℤ)^2 ∣ ((k*t^2:ℕ):ℤ) := ⟨_,hgd⟩
      exact_mod_cast hh
    obtain ⟨l,hl'⟩ := hp2
    rw [mul_comm] at hl'
    have hlo : 0 < l := Nat.pos_of_mul_pos_right (hl' ▸ hk)
    have hpo : Odd p := hp.odd_of_ne_two (by omega)
    have hml : l%8=k%8 := by rw [hl',square_mod hpo]
    have hd' : g.disc=(l:ℤ)*t^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      rw [← hgd,hl']
      push_cast
      ring
    have hr' : Retained t l := retained_cancel hp hpt (hl' ▸ hrt)
    rw [hl']
    exact (ih t htw g hg hd' hlo (by omega) hr').mul_square hpo

end Erdos699I3.Hessian

namespace Erdos699I3.Hessian

/-- Only primes dividing the last Hessian coefficient require a residual
prime factor. This combines the two square-removal procedures. -/
theorem Binary.combined_bounds {w k : ℕ} (f : Binary) (hf : f.Valid)
    (hd : f.disc = (k:ℤ)*w^2) (hk : 0 < k)
    (hm : k%8=0 ∨ k%8=1 ∨ k%8=5) (hw : Odd w)
    (hr : ∀ p : ℕ, p.Prime → p ∣ w → (p:ℤ) ∣ f.C → p ∣ k ∧ (p=3 → 81 ∣ k)) :
    Bounds k := by
  induction w using Nat.strong_induction_on generalizing f with
  | ind w ih =>
    by_cases hbad : ∀ p : ℕ, p.Prime → p ∣ w → (p:ℤ) ∣ f.C
    · apply f.cube_bounds hf hd hk hm
      intro p hp hpw
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        have := Nat.odd_iff.mp hw
        omega
      exact ⟨lt_of_le_of_ne hp.two_le hp2.symm,hr p hp hpw (hbad p hp hpw)⟩
    push Not at hbad
    obtain ⟨p,hp,hpw,hpc⟩ := hbad
    obtain ⟨t,ht⟩ := hpw
    have htw : t < w := by
      rw [ht]
      exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left (ht ▸ hw.pos)) hp.one_lt
    have hto : Odd t := (Nat.odd_mul.mp (ht ▸ hw)).2
    have htm := square_mod (k := k) hto
    have hstep : f.disc=((k*t^2:ℕ):ℤ)*p^2 := by rw [hd,ht]; push_cast; ring
    obtain ⟨g,hgd,hgc,hg8,hgn,_,hgC⟩ := f.descend hp.pos hstep (by omega)
      (Binary.coprime_of_prime hp hpc) hf.1 hf.2.1 hf.2.2
    push_cast at hgd
    apply ih t htw g ⟨hgc,hg8,hgn⟩ hgd hto
    intro q hq hqt hqc
    rw [hgC] at hqc
    exact hr q hq (hqt.trans (by rw [ht]; exact dvd_mul_left _ _)) hqc

private theorem compressed_source {e d C G : ℕ} (hd : d = 1 ∨ d = 3) (hc : d^4*e=C)
    (hm : (C+3)%8 = (3*G^2)%8) :
    (e%8 = 0 ∨ e%8 = 1 ∨ e%8 = 5) ∧ (Odd G → 8 ∣ e) := by
  have hs : G^2%8 = 0 ∨ G^2%8 = 1 ∨ G^2%8 = 4 := by
    have h : G^2%8 = (G%8)^2%8 := by rw [sq,Nat.mul_mod,sq]
    rw [h]
    have hh := Nat.mod_lt G (by decide : 0 < 8)
    interval_cases G%8 <;> decide
  have he : C%8=e%8 := by rcases hd with rfl|rfl <;> norm_num at hc <;> omega
  refine ⟨by omega,?_⟩
  intro ho
  have := Cover.odd_square ho
  omega

private theorem compressed_size {a n H k w : ℕ} (hn : n = H*2^a) (hp : 0 < H)
    (he : 229 ≤ k) (h1 : Odd H → 568 ≤ k) (hz : 16*(k*w^2)*H^4 < 27*n)
    (u : ℕ) (hu : u ∣ n) (ho : Odd u) : 9088*w^2*u^4 < 27*n := by
  have hd : u ∣ H := ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_of_dvd_mul_right
    (hn ▸ hu)
  rcases Nat.even_or_odd H with h|h
  · have h2u := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp h) hd
    have hh := Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_of_dvd hp h2u) 4)
    nlinarith only [Nat.mul_le_mul_right (w^2) hh,hz,Nat.zero_le (w^2*u^4)]
  · have hh := Nat.mul_le_mul (h1 h) (Nat.pow_le_pow_left (Nat.le_of_dvd hp hd) 4)
    nlinarith only [Nat.mul_le_mul_right (w^2) hh,hz]

end Erdos699I3.Hessian

namespace Erdos699I3

/-- Bounds for arbitrary powers of odd primes, with no condition on
the Hessian when at least one factor of each such prime is retained
(four factors at 3). The statement applies to all odd row divisors. -/
theorem i3_hessian_prime_bounds {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Valid ∧
      f.d = -(2^a:ℤ) ∧ 16*e*(n.gcd j*d)^4 < 27*n ∧
      (e%8=0 ∨ e%8=1 ∨ e%8=5) ∧ (Odd (n.gcd j) → 8 ∣ e) ∧
      ∀ k w : ℕ, e=k*w^2 → Odd w →
        (∀ p : ℕ, p.Prime → p ∣ w → (p:ℤ) ∣ f.C → p ∣ k ∧ (p=3 → 81 ∣ k)) →
        Hessian.Bounds k ∧ ∀ u : ℕ, u ∣ n → Odd u → 9088*w^2*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have hn := m.row
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ D.gpos
    rw [← hn,← m.col]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    nlinarith only [hh]
  have hz := Cover.sharp D m.even hn (by omega) (Nat.add_sub_of_le hJ).symm hX
  have hsz : 16*e*(m.G*d)^4 < 27*n := by rw [← he] at hz; nlinarith only [hz]
  have hrow : n=m.G*d*2^a := hn.trans (by rw [hN,mul_assoc])
  have hpos : 0 < m.G*d := Nat.mul_pos D.gpos (by omega)
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  obtain ⟨hem,heo⟩ := Hessian.compressed_source hd he (D.mod_eight hN8 m.oddX)
  rw [← m.gcd]
  have hv : f.Valid := ⟨ho,h8,hc⟩
  refine ⟨a,d,e,f,hd,hrow,ha,hnd,hv,hf,hsz,hem,heo,?_⟩
  intro k w hkw hwo hr
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right (show 0 < k*w^2 by omega)
  have hke : e%8=k%8 := by
    rw [hkw,Nat.mul_mod,Cover.odd_square hwo,mul_one,Nat.mod_mod]
  have hdsc : f.disc=(k:ℤ)*w^2 := by rw [hnd,hkw]; push_cast; rfl
  have hb := f.combined_bounds hv hdsc hk0 (by omega) hwo hr
  have h3 : Odd (m.G*d) → 568 ≤ k := by
    intro hh
    have := heo (Nat.odd_mul.mp hh).1
    exact hb.2.1 (by omega)
  rw [hkw] at hsz
  exact ⟨hb,Hessian.compressed_size hrow hpos hb.1 h3 hsz⟩

end Erdos699I3
