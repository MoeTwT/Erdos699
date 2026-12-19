module

public import Erdos699.CubicHessianSplit

/-!
# Minimum discriminants in a given square class

For disc F = D z², reduce z to a divisor m. The Hessian minimum
is then m q with q² ≤ D. The resulting two-variable norm constraint
has a second parameter q whose range is independent of z.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Core

def Root (D m : ℕ) : Prop := ∃ f : Binary, f.Valid ∧ f.disc = (D:ℤ)*m^2

structure Minimal (D m : ℕ) : Prop where
  Dpos : 0 < D
  mod4 : D%4=0 ∨ D%4=1
  pos : 0 < m
  root : Root D m
  least : ∀ t : ℕ, t ∣ m → Root D t → m ≤ t

theorem Root.minimize {D z : ℕ} (h : Root D z) (hD : 0 < D) (h4 : D%4=0 ∨ D%4=1) (hz : 0 < z) :
    ∃ m : ℕ, m ∣ z ∧ Minimal D m := by
  classical
  have hs : ∃ m : ℕ, m ∣ z ∧ Root D m := ⟨z,dvd_refl _,h⟩
  obtain ⟨hd,hr⟩ := Nat.find_spec hs
  refine ⟨Nat.find hs,hd,hD,h4,Nat.pos_of_dvd_of_pos hd hz,hr,?_⟩
  intro t ht hrt
  exact Nat.find_min' hs ⟨ht.trans hd,hrt⟩

private theorem sq_four (r : ℕ) : r^2%4=0 ∨ r^2%4=1 := by
  rw [sq,Nat.mul_mod]
  have hh := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r%4 <;> decide

namespace Minimal

variable {D m : ℕ} (hm : Minimal D m)
include hm

theorem mult_four (r : ℕ) : D*r^2%4=0 ∨ D*r^2%4=1 := by
  rw [Nat.mul_mod]
  rcases hm.mod4 with h|h <;> rcases sq_four r with h'|h' <;> simp [h,h']

theorem prime_C {p : ℕ} (hp : p.Prime) (hd : p ∣ m) (f : Binary)
    (hf : f.Valid) (he : f.disc=(D:ℤ)*m^2) : (p:ℤ) ∣ f.C := by
  by_contra h
  have hco : IsCoprime (p:ℤ) f.C := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply hp.coprime_iff_not_dvd.mpr
    exact fun h' => h (Int.natAbs_dvd_natAbs.mp h')
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm.pos)
  have hx : f.disc=((D*t^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [he,ht]; push_cast; ring
  obtain ⟨g,hg,hc,h8,hn,_⟩ := f.descend hp.pos hx (hm.mult_four t) hco hf.1 hf.2.1 hf.2.2
  have hh := hm.least t (by rw [ht]; exact dvd_mul_left _ _)
    ⟨g,⟨hc,h8,hn⟩,by rw [hg]; push_cast; rfl⟩
  exact (not_lt.mpr hh) (by rw [ht]; exact lt_mul_of_one_lt_left ht0 hp.one_lt)

theorem odd : Odd m := by
  obtain ⟨f,hf,he⟩ := hm.root
  rcases Nat.even_or_odd m with h|h
  · have hc := hm.prime_C Nat.prime_two (even_iff_two_dvd.mp h) f hf he
    have hco := f.coprime_two hf.1 hf.2.1
    have hu := hco.isUnit_of_dvd hc
    exact (Int.prime_two.not_isUnit hu).elim
  exact h

theorem power {p k : ℕ} (hp : p.Prime) (hd : p^k ∣ m) :
    k ≤ 1 ∨ p=3 ∧ k ≤ 2 := by
  by_contra! h
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact hm.odd.not_two_dvd_nat ((dvd_pow (dvd_refl _) (by omega : k ≠ 0)).trans hd)
  have hl : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  obtain ⟨t,ht⟩ := (pow_dvd_pow p (show 2 ≤ k by omega)).trans hd
  have htp : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm.pos)
  have hpt : 0 < p*t := Nat.mul_pos hp.pos htp
  have hmt : m=p*(p*t) := by rw [ht]; ring
  have hlt : p*t < m := by rw [hmt]; exact lt_mul_of_one_lt_left hpt hp.one_lt
  have h3 : p=3 → 81 ∣ D*(p*t)^2 := by
    intro h3
    subst p
    have h27 := (pow_dvd_pow 3 (show 3 ≤ k by omega)).trans hd
    rw [ht] at h27
    have htd : 3 ∣ t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h27
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul (dvd_refl 3) htd) 2) _
  obtain ⟨f,hf,he⟩ := hm.root
  have hstep : f.disc=((D*(p*t)^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [he,hmt]; push_cast; ring
  have hpd : p ∣ D*(p*t)^2 := dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0)) _
  rcases f.step hf hp hl hstep hpd h3 (hm.mult_four _) with ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
  · exact (not_le.mpr hlt) (hm.least _ (by rw [hmt]; exact dvd_mul_left _ _)
      ⟨g,hg,by rw [hgd]; push_cast; rfl⟩)
  · have hd' : g.disc=(D:ℤ)*t^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.prime_iff_prime_int.mp hp).ne_zero)
      rw [← hgd]
      push_cast
      ring
    have hh := hm.least t (by rw [ht]; exact dvd_mul_left _ _) ⟨g,hg,hd'⟩
    exact (not_le.mpr (lt_trans (lt_mul_of_one_lt_left htp hp.one_lt) hlt)) hh

theorem prime_ABC {p : ℕ} (hp : p.Prime) (hd : p ∣ m) (f : Binary)
    (hf : f.Valid) (he : f.disc=(D:ℤ)*m^2) :
    (p:ℤ) ∣ f.A ∧ (p:ℤ) ∣ f.B ∧ (p:ℤ) ∣ f.C := by
  have hC := hm.prime_C hp hd f hf he
  have hB : (p:ℤ) ∣ f.B := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=2)
    rw [show f.B^2=4*f.A*f.C-3*((D:ℤ)*m^2) by rw [← he]; linarith only [f.det]]
    exact dvd_sub (hC.mul_left _) (((dvd_pow (show (p:ℤ) ∣ (m:ℤ) by exact_mod_cast hd)
      (by decide : 2 ≠ 0)).mul_left _).mul_left _)
  let g := f.change 1 0 8 1
  have hg : g.Valid := by
    obtain ⟨⟨c,hc⟩,⟨d,hd'⟩,hn⟩ := hf
    refine ⟨?_,?_,f.change_nonzero hn (by ring)⟩
    · exact ⟨96*f.a+8*f.b+c,by simp only [g,Binary.change,hc]; ring⟩
    · exact ⟨64*f.a+8*f.b+f.c+d,by simp only [g,Binary.change,Binary.eval,hd']; ring⟩
  have hgC := hm.prime_C hp hd g hg (by simp [g,Binary.change_disc,he])
  have h2 : IsCoprime (p:ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact Nat.coprime_two_right.mpr ((Nat.odd_mul.mp
      (show Odd (p*(m/p)) by rw [Nat.mul_div_cancel' hd]; exact hm.odd)).1)
  refine ⟨(h2.pow_right (n := 6)).dvd_of_dvd_mul_left ?_,hB,hC⟩
  rw [show (2:ℤ)^6*f.A=g.C-8*f.B-f.C by
    simp only [g,Binary.C,Binary.B,Binary.A,Binary.change,Binary.eval]; ring]
  exact dvd_sub (dvd_sub hgC (hB.mul_left _)) hC

theorem all_powers {p k : ℕ} (hp : p.Prime) (hd : p^k ∣ m) (f : Binary)
    (hf : f.Valid) (he : f.disc=(D:ℤ)*m^2) :
    (p:ℤ)^k ∣ f.A ∧ (p:ℤ)^k ∣ f.B ∧ (p:ℤ)^k ∣ f.C := by
  by_cases hk : k=0
  · simp [hk]
  obtain ⟨hA,hB,hC⟩ := hm.prime_ABC hp ((dvd_pow (dvd_refl p) hk).trans hd) f hf he
  rcases (hm.power hp hd) with h|⟨hp',hk'⟩
  · simpa [show k=1 by omega] using And.intro hA (And.intro hB hC)
  by_cases h1 : k=1
  · simpa [h1] using And.intro hA (And.intro hB hC)
  subst p
  rw [show k=2 by omega]
  have hb : (3:ℤ) ∣ f.b := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [show f.b^2=f.A+3*(f.a*f.c) by unfold Binary.A; ring]
    exact dvd_add hA (dvd_mul_right _ _)
  have hc : (3:ℤ) ∣ f.c := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [show f.c^2=f.C+3*(f.b*f.d) by unfold Binary.C; ring]
    exact dvd_add hC (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  refine ⟨⟨b^2-f.a*c,?_⟩,⟨b*c-f.a*f.d,?_⟩,⟨c^2-b*f.d,?_⟩⟩ <;>
    simp only [Binary.A,Binary.B,Binary.C,hb,hc] <;> norm_num <;> ring

theorem divides_direction (f : Binary) (hf : f.Valid) (he : f.disc=(D:ℤ)*m^2)
    (u v s t : ℤ) : (m:ℤ) ∣ (f.change u v s t).A := by
  rw [Binary.change_A]
  apply dvd_mul_of_dvd_right
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  obtain ⟨hA,hB,hC⟩ := hm.all_powers hp hd f hf he
  have hh := dvd_add (dvd_add (hA.mul_right (u^2)) ((hB.mul_right u).mul_right v))
    (hC.mul_right (v^2))
  simpa using Int.natAbs_dvd_natAbs.mpr hh

theorem noninert {p : ℕ} (hp : p.Prime) (hl : 3 < p) (hd : p ∣ m) :
    ¬ Inert p D := by
  intro hi
  obtain ⟨t,ht⟩ := hd
  have hpt : ¬ p ∣ t := by
    intro h
    have hpt : p^2 ∣ m := by rw [ht,sq]; exact Nat.mul_dvd_mul (dvd_refl _) h
    have := hm.power hp hpt
    omega
  have hi' : Inert p (D*t^2) := by
    intro x y h
    have hx := hi x ((t:ℤ)*y) (by
      rw [show x^2+3*D*((t:ℤ)*y)^2=x^2+3*((D*t^2:ℕ):ℤ)*y^2 by push_cast; ring]
      exact h)
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hx).resolve_left (by exact_mod_cast hpt)
  obtain ⟨f,hf,he⟩ := hm.root
  have hx : f.disc=((D*t^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [he,ht]; push_cast; ring
  obtain ⟨g,hg,hgd⟩ := f.inert_descent hf hx (hm.mult_four t) (hp.odd_of_ne_two (by omega))
    (fun q hq hqp => by
      have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst q
      exact ⟨hl,hi'⟩)
  have hh := hm.least t (by rw [ht]; exact dvd_mul_left _ _)
    ⟨g,hg,by rw [hgd]; push_cast; rfl⟩
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm.pos)
  exact (not_lt.mpr hh) (by rw [ht]; exact lt_mul_of_one_lt_left ht0 hp.one_lt)

theorem norm : ∃ q r a : ℕ, 0 < q ∧ 0 < r ∧ 0 < a ∧ q^2 ≤ D ∧
    4*m*q^3=r^2+27*D*a^2 ∧ (D%8=1 → 2 ∣ a) ∧
    (∃ b : ℤ, (4:ℤ)*q ∣ b^2+3*D) := by
  obtain ⟨f,hf,he⟩ := hm.root
  have hm0 := hm.pos
  have hD0 := hm.Dpos
  have hmZ : 0 < (m:ℤ) := by omega
  have he' : f.disc=((D*m^2:ℕ):ℤ) := by rw [he]; push_cast; rfl
  have hd0 : 0 < D*m^2 := by positivity
  obtain ⟨u,v,s,t,hdet,hk,hb⟩ := f.reduce hd0 he'
  let g := f.change u v s t
  have hgn : g.Nonzero := f.change_nonzero hf.2.2 hdet
  have hge : g.disc=(D:ℤ)*m^2 := by simp [g,Binary.change_disc,hdet,he]
  have hg0 : 0 < g.A := hk
  obtain ⟨q,hq⟩ := (show (m:ℤ) ∣ g.A from hm.divides_direction f hf he u v s t)
  have hq0 : 0 < q := pos_of_mul_pos_right (hq ▸ hg0) hmZ.le
  have hq2 : q^2 ≤ (D:ℤ) := by
    change g.A^2 ≤ ((D*m^2:ℕ):ℤ) at hb
    rw [hq] at hb
    push_cast at hb
    apply le_of_mul_le_mul_left _ (pow_pos hmZ 2)
    linarith only [hb]
  have hg := g.norm
  rw [hge,hq] at hg
  have hpm : (m:ℤ) ∣ g.P := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    exact ⟨4*m*q^3-27*D*g.a^2,by linear_combination -hg⟩
  obtain ⟨r,hr⟩ := hpm
  have hnorm : 4*(m:ℤ)*q^3=r^2+27*D*g.a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hmZ.ne')
    rw [hr] at hg
    linear_combination hg
  have hr0 : r ≠ 0 := by
    intro h
    have hgp := g.depressed hgn 0
    simp [hr,h] at hgp
  have ha0 : g.a ≠ 0 := by simpa [Binary.eval] using hgn 1 0 (Or.inl one_ne_zero)
  refine ⟨q.toNat,r.natAbs,g.a.natAbs,by omega,Int.natAbs_pos.mpr hr0,Int.natAbs_pos.mpr ha0,
    ?_,?_,?_,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hq0.le]
    exact hq2
  · zify
    rw [Int.toNat_of_nonneg hq0.le,sq_abs,sq_abs]
    exact hnorm
  · intro h
    have hh : (D*m^2)%8=1 := by rw [Nat.mul_mod,h,Cover.odd_square hm.odd]
    exact Int.natAbs_dvd_natAbs.mpr (f.even_eval he' hf.1 hf.2.1 hh u v)
  · have hc : (m:ℤ) ∣ g.C := by
      have hx := hm.divides_direction f hf he s t u v
      convert hx using 1
      simp only [g,Binary.C,Binary.A,Binary.change,Binary.eval]
      ring
    obtain ⟨c,hc⟩ := hc
    have hdet' := g.det
    rw [hge,hq,hc] at hdet'
    have hB : (m:ℤ) ∣ g.B := by
      apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      exact ⟨4*q*c-3*D,by linear_combination -hdet'⟩
    obtain ⟨b,hB⟩ := hB
    rw [hB] at hdet'
    refine ⟨b,c,?_⟩
    rw [Int.toNat_of_nonneg hq0.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hmZ.ne')
    linear_combination -hdet'

end Minimal
end Erdos699I3.Hessian.Core

namespace Erdos699I3.Hessian

theorem Binary.core (f : Binary) {D z : ℕ} (hf : f.Valid) (hz : 0 < z) (hD : 0 < D)
    (h4 : D%4=0 ∨ D%4=1) (hd : f.disc=(D:ℤ)*z^2) :
    ∃ m q r a : ℕ, m ∣ z ∧ Odd m ∧ (∀ p k : ℕ, p.Prime → p^k ∣ m → k ≤ 1 ∨ p=3 ∧ k ≤ 2) ∧
      (∀ p : ℕ, p.Prime → 3 < p → p ∣ m → ¬ Inert p D) ∧
      0 < q ∧ 0 < r ∧ 0 < a ∧ q^2 ≤ D ∧ 4*m*q^3=r^2+27*D*a^2 ∧
      (D%8=1 → 2 ∣ a) ∧ (∃ b : ℤ, (4:ℤ)*q ∣ b^2+3*D) := by
  obtain ⟨m,hm,hmin⟩ := Core.Root.minimize (show Core.Root D z from ⟨f,hf,hd⟩) hD h4 hz
  obtain ⟨q,r,a,hq,hr,ha,hq2,he,h8,hb⟩ := hmin.norm
  exact ⟨m,q,r,a,hm,hmin.odd,fun _ _ hp hd' => hmin.power hp hd',
    fun _ hp hl hd' => hmin.noninert hp hl hd',hq,hr,ha,hq2,he,h8,hb⟩

end Erdos699I3.Hessian
