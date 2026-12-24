module

public import Erdos699.CubicInertTwist
import all Erdos699.CubicInertTwist
import all Erdos699.CubicHessianPowers

/-!
# Simultaneous removal of square and sixth powers

Removing a sixth power u⁶ splits u into two factors. One multiplies the
last cubic coefficient by its cube. The other divides the last Hessian
coefficient by its square. This retains a simple root at any previously
removed prime and detects new roots at unramified directions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- Record the two scaling factors through the entire sixth-power descent. -/
theorem sixth_scales {k u : ℕ} (f : Binary) (hf : f.Valid)
    (hd : f.disc=(k:ℤ)*u^6) (hm : k%4=0 ∨ k%4=1)
    (hu : Odd u) (hu3 : ¬ 3 ∣ u) (hprim : f.UnitAt u) :
    ∃ (g : Binary) (v s : ℕ), g.Valid ∧ g.disc=k ∧ u=v*s ∧
      g.d=(v:ℤ)^3*f.d ∧ f.C=(s:ℤ)^2*g.C := by
  induction u using Nat.strong_induction_on generalizing f with
  | ind u ih =>
    by_cases h1 : u=1
    · exact ⟨f,1,1,hf,by simpa [h1] using hd,by simp [h1],by simp,by simp⟩
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd h1
    have hp2 : p ≠ 2 := fun h => hu.not_two_dvd_nat (h ▸ hpu)
    have hp3 : p ≠ 3 := fun h => hu3 (h ▸ hpu)
    have h2 : IsCoprime (p:ℤ) 2 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)
    have h3 : IsCoprime (p:ℤ) 3 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact hp.coprime_iff_not_dvd.mpr (fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    have hpi := Nat.prime_iff_prime_int.mp hp
    obtain ⟨t,ht⟩ := hpu
    have htu : t < u := by
      rw [ht]
      exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left (ht ▸ hu.pos)) hp.one_lt
    have htd : t ∣ u := by rw [ht]; exact dvd_mul_left _ _
    have hto : Odd t := (Nat.odd_mul.mp (ht ▸ hu)).2
    have ht3 : ¬ 3 ∣ t := fun h => hu3 (h.trans htd)
    have he : f.disc=((k*t^6:ℕ):ℤ)*(p:ℤ)^6 := by rw [hd,ht]; push_cast; ring
    by_cases hC : (p:ℤ) ∣ f.C
    · have hdp := coprime_prime hp (hprim p hp (by rw [ht]; exact dvd_mul_right _ _) hC)
      obtain ⟨g,hg,hgd,hgt,hgC⟩ := f.tame hf hpi h3 h2 hdp he hC
      push_cast at hgd
      have hgprim : g.UnitAt t := by
        intro q hq hqt hqc
        rw [hgt]
        apply hprim q hq (hqt.trans htd)
        rw [hgC]
        exact hqc.mul_left _
      obtain ⟨r,v,s,hr,hrd,ht',hrt,hrC⟩ := ih t htu g hg hgd hto ht3 hgprim
      exact ⟨r,v,p*s,hr,hrd,by rw [ht,ht']; ring,by rw [hrt,hgt],
        by rw [hgC,hrC]; push_cast; ring⟩
    have hc : IsCoprime ((p^3:ℕ):ℤ) f.C := by push_cast; exact (coprime_prime hp hC).pow_left
    have he' : f.disc=((k*t^6:ℕ):ℤ)*((p^3:ℕ):ℤ)^2 := by rw [he]; push_cast; ring
    have hm' : k*t^6%4=0 ∨ k*t^6%4=1 := by have := six_mod (k:=k) hto; omega
    obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgC⟩ := f.descend (pow_pos hp.pos 3) he' hm' hc
      hf.1 hf.2.1 hf.2.2
    push_cast at hgt hgd
    have hgprim : g.UnitAt t := by
      intro q hq hqt hqc hqd
      rw [hgC] at hqc
      rw [hgt] at hqd
      have hqi := Nat.prime_iff_prime_int.mp hq
      have hqp := hqi.dvd_of_dvd_pow ((hqi.dvd_mul.mp hqd).resolve_right
        (hprim q hq (hqt.trans htd) hqc))
      have hqe := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp)
      exact hC (hqe ▸ hqc)
    obtain ⟨r,v,s,hr,hrd,ht',hrt,hrC⟩ := ih t htu g ⟨hgc,hg8,hgn⟩ hgd hto ht3 hgprim
    exact ⟨r,p*v,s,hr,hrd,by rw [ht,ht']; ring,by rw [hrt,hgt]; push_cast; ring,
      hgC.symm.trans hrC⟩

/-- A factor at which the quadratic form is anisotropic, or a prime
occurring exactly once in E. Both force a unit in the marked direction. -/
def Nonsplit (p E : ℕ) : Prop :=
  Inert p E ∨ (p ∣ E ∧ ¬ p^2 ∣ E)

private theorem avoid_ramified {Z V H : ℤ} {p E : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hE : p ∣ E) (hE2 : ¬ p^2 ∣ E)
    (hz : Z ≠ 0) (he : 4*Z^2*(H^2*Z-9)=27*(E:ℤ)*V^2) :
    ¬ (p:ℤ) ∣ Z := by
  intro h
  obtain ⟨z,v,hco,hz',hv'⟩ := Nat.exists_coprime Z.natAbs V.natAbs
  let g := Z.natAbs.gcd V.natAbs
  have hg : (g:ℤ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left V.natAbs (show 0<Z.natAbs by omega)
    unfold g
    omega
  have h₁ : ((z:ℤ)*g)^2=Z^2 := by
    rw [← Nat.cast_mul,← hz',Int.natCast_natAbs,sq_abs]
  have h₂ : ((v:ℤ)*g)^2=V^2 := by
    rw [← Nat.cast_mul,← hv',Int.natCast_natAbs,sq_abs]
  have hred : 4*(z:ℤ)^2*(H^2*Z-9)=27*(E:ℤ)*v^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [← h₁,← h₂] at he
    linear_combination he
  have hpi := Nat.prime_iff_prime_int.mp hp
  have htwo : IsCoprime (p:ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
  have hthree : IsCoprime (p:ℤ) 3 :=
    coprime_prime hp (fun h => (Nat.not_le.mpr hl)
      (Nat.le_of_dvd (by decide : 0 < 3) (by exact_mod_cast h)))
  have hfac : ¬(p:ℤ) ∣ H^2*Z-9 := by
    intro hh
    have h9 : (p:ℤ) ∣ 3^2 := (dvd_sub_right (h.mul_left (H^2))).mp hh
    exact hpi.not_isUnit (hthree.isUnit_of_dvd (hpi.dvd_of_dvd_pow h9))
  have hpz : (p:ℤ) ∣ z := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    apply (htwo.pow_right (n:=2)).dvd_of_dvd_mul_left
    refine (hpi.dvd_mul.mp (show (p:ℤ) ∣ (2^2*(z:ℤ)^2)*(H^2*Z-9) from ?_)).resolve_right hfac
    rw [show (2:ℤ)^2=4 by norm_num,hred]
    exact ((show (p:ℤ) ∣ E by exact_mod_cast hE).mul_left _).mul_right _
  have hpv : (p:ℤ) ∣ v := by
    obtain ⟨b,hb⟩ := hE
    have hpb : ¬ p ∣ b := by
      intro h
      apply hE2
      rw [hb,sq]
      exact Nat.mul_dvd_mul (dvd_refl _) h
    have h27 : IsCoprime (p:ℤ) 27 := hthree.pow_right (n:=3)
    apply hpi.dvd_of_dvd_pow (n:=2)
    apply (coprime_prime hp (by exact_mod_cast hpb : ¬(p:ℤ) ∣ b)).dvd_of_dvd_mul_left
    apply h27.dvd_of_dvd_mul_left
    obtain ⟨w,hw⟩ := hpz
    rw [hb,Nat.cast_mul,hw] at hred
    refine ⟨4*w^2*(H^2*Z-9),?_⟩
    apply mul_left_cancel₀ hpi.ne_zero
    linear_combination -hred
  have hd := Nat.dvd_gcd (show p ∣ z by exact_mod_cast hpz) (show p ∣ v by exact_mod_cast hpv)
  rw [hco.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- The square may contain powers of two and primes ramified just once
in E. No constraint on the prime factors of the sixth power, beyond
coprimality to six, is required. The two factors can overlap. -/
theorem marked_scales (f : Binary) {E w u a : ℕ} (hv : f.Valid)
    (ht : f.d=-(2^a:ℤ)) (hx : f.disc=(E:ℤ)*w^2*u^6)
    (hE : E%4=0 ∨ E%4=1) (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (hco : IsCoprime (w:ℤ) f.C) :
    ∃ (g : Binary) (v s : ℕ), g.Valid ∧ g.disc=E ∧ u=v*s ∧
      g.d=(v:ℤ)^3*w*f.d ∧ f.C=(s:ℤ)^2*g.C := by
  have h₁ : f.disc=((E*u^6:ℕ):ℤ)*w^2 := by rw [hx]; push_cast; ring
  have h₄ : (E*u^6)%4=0 ∨ (E*u^6)%4=1 := by
    have := six_mod (k:=E) hu
    omega
  obtain ⟨r,hrd,hrc,hr8,hrn,hrt,hrC⟩ := f.descend hw h₁ h₄ hco hv.1 hv.2.1 hv.2.2
  have hprim : r.UnitAt u := by
    intro p hp hpu hpc hpd
    rw [hrC] at hpc
    rw [hrt,ht,mul_neg,dvd_neg] at hpd
    have hpi := Nat.prime_iff_prime_int.mp hp
    rcases hpi.dvd_mul.mp hpd with h|h
    · exact hpi.not_isUnit (hco.isUnit_of_dvd' h hpc)
    · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (show p ∣ 2 by exact_mod_cast hpi.dvd_of_dvd_pow h)
      exact hu.not_two_dvd_nat (hp2 ▸ hpu)
  push_cast at hrd
  obtain ⟨g,v,s,hg,hgd,hus,hgt,hgC⟩ := r.sixth_scales ⟨hrc,hr8,hrn⟩ hrd hE hu hu3 hprim
  exact ⟨g,v,s,hg,hgd,hus,by rw [hgt,hrt,mul_assoc],hrC.symm.trans hgC⟩

/-- A square removal is admissible when its odd prime factors are either
inert or ramified exactly once in the remaining discriminant. -/
def Admissible (E w : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ w → p=2 ∨ (3 < p ∧ Nonsplit p E)

/-- A single resulting cubic witnesses the simultaneous root conditions
for all the obstructing primes. -/
theorem marked_roots (f : Binary) {e E w u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hE : E%4=0 ∨ E%4=1) (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (hi : Admissible E w) (hx : e=E*w^2*u^6) :
    ∃ (g : Binary) (v s : ℕ), g.Valid ∧ g.disc=E ∧ u=v*s ∧
      g.d=(v:ℤ)^3*w*f.d ∧ f.C=(s:ℤ)^2*g.C ∧
      ∀ p : ℕ, p.Prime → 3 < p → p ∣ w*u → Nonsplit p E →
        (p:ℤ) ∣ g.d ∧ ¬ (p:ℤ) ∣ g.C := by
  have hc := cover_fact f D hd' he hz
  rw [hx] at hc
  push_cast at hc
  have h0 : f.C ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    have := D.xpos
    omega
  have hred : 4*f.C^2*(((d:ℤ)*G)^2*f.C-9)=27*(E:ℤ)*((w:ℤ)*u^3*((G:ℤ)*N-2))^2 := by
    linear_combination hc
  have avoid (p : ℕ) (hp : p.Prime) (hl : 3 < p) (h : Nonsplit p E) :
      ¬ (p:ℤ) ∣ f.C := by
    rcases h with h|⟨h,h'⟩
    · exact avoid_inert hp hl h h0 hred
    · exact avoid_ramified hp hl h h' h0 hred
  have hco : IsCoprime (w:ℤ) f.C := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp hpw hpc
    have hpc' : (p:ℤ) ∣ f.C := Int.natAbs_dvd_natAbs.mp hpc
    rcases hi p hp hpw with rfl|⟨hl,h⟩
    · exact Int.prime_two.not_isUnit ((f.coprime_two hv.1 hv.2.1).isUnit_of_dvd hpc')
    exact avoid p hp hl h hpc'
  have hdisc : f.disc=(E:ℤ)*w^2*u^6 := by rw [hd,hx]; push_cast; rfl
  obtain ⟨g,v,s,hg,hgd,hus,hgt,hgC⟩ := f.marked_scales hv ht hdisc hE hw hu hu3 hco
  refine ⟨g,v,s,hg,hgd,hus,hgt,hgC,?_⟩
  intro p hp hl hpu hns
  have hn := avoid p hp hl hns
  rw [hgC] at hn
  refine ⟨?_,fun h => hn (h.mul_left _)⟩
  rw [hgt]
  apply dvd_mul_of_dvd_left
  rw [hus] at hpu
  rcases hp.dvd_mul.mp hpu with h|h
  · exact dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ w) _
  rcases hp.dvd_mul.mp h with h|h
  · exact dvd_mul_of_dvd_left (dvd_pow (by exact_mod_cast h : (p:ℤ) ∣ v) (by decide : 3 ≠ 0)) _
  exact (hn ((dvd_pow (by exact_mod_cast h : (p:ℤ) ∣ s) (by decide : 2 ≠ 0)).mul_right _)).elim

/-- One local obstruction rules out the entire family. In particular the
obstructing prime can occur only in the arbitrary sixth power. -/
theorem exclude_marked_twists (f : Binary) {e E w u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hE : E%4=0 ∨ E%4=1) (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (hi : Admissible E w)
    (hr : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ w*u ∧ Nonsplit p E ∧
      ∀ g : Binary, g.Valid → g.disc=E → (p:ℤ) ∣ g.d → (p:ℤ) ∣ g.C) :
    e ≠ E*w^2*u^6 := by
  intro hx
  obtain ⟨g,_,_,hg,hgd,_,_,_,hr'⟩ := f.marked_roots hv hd ht D hd' he hz hE hw hu hu3 hi hx
  obtain ⟨p,hp,hl,hpu,hns,h⟩ := hr
  obtain ⟨h1,h2⟩ := hr' p hp hl hpu hns
  exact h2 (h g hg hgd h1)

end Erdos699I3.Hessian.Binary
