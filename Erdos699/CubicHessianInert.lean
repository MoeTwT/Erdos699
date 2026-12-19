module

public import Erdos699.CubicHessianPowers

/-!
# Removing squares at inert primes

If disc F = k w², each prime of w is greater than three and
x² + 3 k y² has no nonzero zero modulo those primes, then
a valid integral binary cubic of discriminant k exists.
-/

@[expose] public section
namespace Erdos699I3.Hessian

def Inert (p k : ℕ) : Prop :=
  ∀ x y : ℤ, (p:ℤ) ∣ x^2+3*k*y^2 → (p:ℤ) ∣ y

namespace Binary

private theorem at_tail (f : Binary) :
    4*f.C^3=(2*f.c^3-9*f.d*f.c*f.b+27*f.d^2*f.a)^2+27*f.disc*f.d^2 := by
  unfold C disc
  ring

private theorem tail_dvd (f : Binary) {p k t : ℕ} (hp : p.Prime)
    (h3 : 3 < p) (hpt : ¬ p ∣ t) (hi : Inert p k)
    (he : f.disc=((k*t^2:ℕ):ℤ)*(p:ℤ)^2) (hc : (p:ℤ) ∣ f.C) : (p:ℤ) ∣ f.d := by
  obtain ⟨c,hc⟩ := hc
  have hpi := Nat.prime_iff_prime_int.mp hp
  let P := 2*f.c^3-9*f.d*f.c*f.b+27*f.d^2*f.a
  have hn := f.at_tail
  change 4*f.C^3=P^2+27*f.disc*f.d^2 at hn
  rw [hc,he] at hn
  push_cast at hn
  have hP : (p:ℤ) ∣ P := by
    apply hpi.dvd_of_dvd_pow (n := 2)
    refine ⟨4*(p:ℤ)^2*c^3-27*k*t^2*p*f.d^2,?_⟩
    linear_combination -hn
  obtain ⟨r,hr⟩ := hP
  rw [hr] at hn
  have hy : (p:ℤ) ∣ 3*t*f.d := by
    apply hi r
    refine ⟨4*c^3,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hpi.ne_zero)
    linear_combination -hn
  apply (hpi.dvd_mul.mp hy).resolve_left
  intro hd
  rcases hpi.dvd_mul.mp hd with h|h
  · exact (Nat.not_le.mpr h3) (Nat.le_of_dvd (by decide : 0 < 3) (by exact_mod_cast h))
  · exact hpt (by exact_mod_cast h)

private theorem valid_shift (f : Binary) (hf : f.Valid) (z : ℤ) :
    (f.change 1 0 (8*z) 1).Valid := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩,hn⟩ := hf
  refine ⟨?_,?_,f.change_nonzero hn (by ring)⟩
  · exact ⟨96*f.a*z^2+8*f.b*z+c,by simp only [change,hc]; ring⟩
  · exact ⟨64*f.a*z^3+8*f.b*z^2+f.c*z+d,by simp only [change,eval,hd]; ring⟩

private theorem simple_inert (f : Binary) {p k t : ℕ} (hp : p.Prime)
    (h3 : 3 < p) (hpt : ¬ p ∣ t) (hi : Inert p k) (hf : f.Valid)
    (he : f.disc=((k*t^2:ℕ):ℤ)*(p:ℤ)^2) (hm : (k*t^2)%4=0 ∨ (k*t^2)%4=1) :
    ∃ g : Binary, g.Valid ∧ g.disc=((k*t^2:ℕ):ℤ) := by
  by_contra hn
  have hbad : ∀ r : Binary, r.Valid → r.disc=f.disc → (p:ℤ) ∣ r.C ∧ (p:ℤ) ∣ r.d := by
    intro r hv hr
    have hd := hr.trans he
    have hc : (p:ℤ) ∣ r.C := by
      by_contra h
      have hco : IsCoprime (p:ℤ) r.C := by
        rw [Int.isCoprime_iff_nat_coprime]
        apply hp.coprime_iff_not_dvd.mpr
        exact fun h' => h (Int.natAbs_dvd_natAbs.mp h')
      obtain ⟨g,hg,hgc,hg8,hgn,_⟩ := r.descend hp.pos hd hm hco hv.1 hv.2.1 hv.2.2
      exact hn ⟨g,⟨hgc,hg8,hgn⟩,hg⟩
    exact ⟨hc,r.tail_dvd hp h3 hpt hi hd hc⟩
  obtain ⟨hC,hd⟩ := hbad f hf rfl
  have hpos := (hbad _ (f.valid_shift hf 1) (by simp [change_disc])).2
  have hneg := (hbad _ (f.valid_shift hf (-1)) (by simp [change_disc])).2
  have hpi := Nat.prime_iff_prime_int.mp hp
  have h2 : IsCoprime (p:ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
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
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  have hf' : f=(Binary.mk a b c d).scale p := by
    cases f
    simp only [scale,Binary.mk.injEq] at *
    exact ⟨ha,hb,hc,hd⟩
  rw [hf',scale_disc] at he
  have hpk : (p:ℤ) ∣ ((k*t^2:ℕ):ℤ) := by
    refine ⟨p*(Binary.mk a b c d).disc,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 hpi.ne_zero)
    linear_combination -he
  have hk : p ∣ k := (hp.coprime_iff_not_dvd.mpr hpt).pow_right 2 |>.dvd_of_dvd_mul_right
    (by exact_mod_cast hpk)
  apply hpi.not_dvd_one
  apply hi 0
  simpa using (show (p:ℤ) ∣ (k:ℤ) by exact_mod_cast hk).mul_left 3

/-- Removing every square at primes inert in the indicated quadratic
algebra gives another integral cubic, with all three validity properties. -/
theorem inert_descent (f : Binary) {k w : ℕ} (hf : f.Valid)
    (hd : f.disc=(k:ℤ)*w^2) (hm : k%4=0 ∨ k%4=1) (hw : Odd w)
    (hi : ∀ p : ℕ, p.Prime → p ∣ w → 3 < p ∧ Inert p k) :
    ∃ g : Binary, g.Valid ∧ g.disc=k := by
  induction w using Nat.strong_induction_on generalizing f with
  | ind w ih =>
    by_cases h1 : w=1
    · exact ⟨f,hf,by simpa [h1] using hd⟩
    obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨hl,hpi⟩ := hi p hp hpw
    obtain ⟨t,ht⟩ := hpw
    have hto := (Nat.odd_mul.mp (ht ▸ hw)).2
    have htw : t < w := by rw [ht]; exact lt_mul_of_one_lt_left hto.pos hp.one_lt
    have htd : t ∣ w := by rw [ht]; exact dvd_mul_left _ _
    have htm : k*t^2%8=k%8 := by rw [Nat.mul_mod,Cover.odd_square hto,mul_one,Nat.mod_mod]
    have hmt : (k*t^2)%4=0 ∨ (k*t^2)%4=1 := by omega
    have hstep : f.disc=((k*t^2:ℕ):ℤ)*p^2 := by rw [hd,ht]; push_cast; ring
    have hdone : (∃ g : Binary, g.Valid ∧ g.disc=((k*t^2:ℕ):ℤ)) →
        ∃ g : Binary, g.Valid ∧ g.disc=k := by
      rintro ⟨g,hg,hgd⟩
      push_cast at hgd
      exact ih t htw g hg hgd hto (fun q hq hdq => hi q hq (hdq.trans htd))
    by_cases hpt : p ∣ t
    · have hdv : p ∣ k*t^2 := dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) _
      rcases f.step hf hp (by omega) hstep hdv (by omega) hmt with h|⟨g,hg,hgd⟩
      · exact hdone h
      obtain ⟨s,hs⟩ := hpt
      have hst : s ∣ t := by rw [hs]; exact dvd_mul_left _ _
      have hso := (Nat.odd_mul.mp (hs ▸ hto)).2
      have hd' : g.disc=(k:ℤ)*s^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (show (p:ℤ) ≠ 0 by omega))
        rw [← hgd,hs]
        push_cast
        ring
      exact ih s (lt_of_le_of_lt (Nat.le_of_dvd hto.pos hst) htw) g hg hd' hso
        (fun q hq hdq => hi q hq ((hdq.trans hst).trans htd))
    exact hdone (f.simple_inert hp hl hpt hpi hf hstep hmt)

end Binary
end Erdos699I3.Hessian

namespace Erdos699I3

theorem i3_hessian_inert {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Valid ∧
      f.d = -(2^a:ℤ) ∧ 16*e*(n.gcd j*d)^4 < 27*n ∧
      ∀ k w : ℕ, e=k*w^2 → Odd w →
        (∀ p : ℕ, p.Prime → p ∣ w → 3 < p ∧ Hessian.Inert p k) →
        (∃ g : Hessian.Binary, g.Valid ∧ g.disc=k) ∧ Hessian.Witness k ∧ Hessian.Bounds k := by
  obtain ⟨a,d,e,f,hd,hn,ha,he,hf,ht,hs,hem,_,hb⟩ := i3_hessian_prime_bounds hj hjn hg
  have hl := (hb e 1 (by simp) (by decide) (by
    intro p hp h
    exact (hp.not_dvd_one h).elim)).1.1
  refine ⟨a,d,e,f,hd,hn,ha,he,hf,ht,hs,?_⟩
  intro k w hkw hw hi
  have hk := Nat.pos_of_mul_pos_right (show 0 < k*w^2 by omega)
  have hke : e%8=k%8 := by rw [hkw,Nat.mul_mod,Cover.odd_square hw,mul_one,Nat.mod_mod]
  have hd' : f.disc=(k:ℤ)*w^2 := by rw [he,hkw]; push_cast; rfl
  obtain ⟨g,hg,hgd⟩ := f.inert_descent hf hd' (by omega) hw hi
  have v := g.witness hk hgd hg.1 hg.2.1 hg.2.2
  obtain ⟨h1,h2⟩ := v.bounds (by omega)
  exact ⟨⟨g,hg,hgd⟩,v,h1,h2,v.split_bound,g.odd_bound hgd (by omega) hg.1 hg.2.1 hg.2.2⟩

end Erdos699I3
