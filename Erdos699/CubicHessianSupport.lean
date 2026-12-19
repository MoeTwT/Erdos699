module

public import Erdos699.CubicHessianCore

/-!
# A prime obstruction in the original Hessian

For a fixed square class D, the new minimum may be chosen with prime
support in the last Hessian coefficient of the original cubic. A prime
greater than three dividing D exactly once cannot divide that minimum.
-/

@[expose] public section
namespace Erdos699I3.Hessian

theorem Core.Minimal.no_ramified {D m p : ℕ} (h : Core.Minimal D m)
    (hp : p.Prime) (hl : 3 < p) (hd : p ∣ m) (hpD : p ∣ D) : p^2 ∣ D := by
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ h.pos)
  have hpt : ¬ p ∣ t := by
    intro hpt
    have hpm : p^2 ∣ m := by rw [ht,sq]; exact Nat.mul_dvd_mul (dvd_refl _) hpt
    have := h.power hp hpm
    omega
  obtain ⟨f,hf,he⟩ := h.root
  have hf' : f.disc=((D*t^2:ℕ):ℤ)*p^2 := by rw [he,ht]; push_cast; ring
  rcases f.step hf hp (by omega) hf' (dvd_mul_of_dvd_left hpD _) (by omega)
    (h.mult_four _) with ⟨g,hg,hdg⟩|⟨g,hg,hdg⟩
  · have hmt := h.least t (by rw [ht]; exact dvd_mul_left _ _)
      ⟨g,hg,by rw [hdg]; push_cast; rfl⟩
    exact ((not_le.mpr (show t < m by rw [ht]; exact lt_mul_of_one_lt_left ht0 hp.one_lt)) hmt).elim
  · have hdZ : (p:ℤ)^2 ∣ ((D*t^2:ℕ):ℤ) := ⟨g.disc,hdg⟩
    have hdN : p^2 ∣ D*t^2 := by exact_mod_cast hdZ
    exact ((hp.coprime_iff_not_dvd.mpr hpt).pow_left 2 |>.pow_right 2).dvd_of_dvd_mul_right hdN

theorem Core.Minimal.three_square {D m : ℕ} (h : Core.Minimal D m)
    (h3 : 3 ∣ m) (hD : ¬ 3 ∣ D) : 9 ∣ m := by
  obtain ⟨f,hf,he⟩ := h.root
  obtain ⟨ha,hb,hc⟩ := h.prime_ABC Nat.prime_three h3 f hf he
  have hbf : (3:ℤ) ∣ f.b := Int.prime_three.dvd_of_dvd_pow (n := 2)
    (by rw [show f.b^2=f.A+3*(f.a*f.c) by unfold Binary.A; ring]; exact dvd_add ha (dvd_mul_right _ _))
  have hcf : (3:ℤ) ∣ f.c := Int.prime_three.dvd_of_dvd_pow (n := 2)
    (by rw [show f.c^2=f.C+3*(f.b*f.d) by unfold Binary.C; ring]; exact dvd_add hc (dvd_mul_right _ _))
  obtain ⟨b,hb'⟩ := hbf
  obtain ⟨c,hc'⟩ := hcf
  have h9a : (9:ℤ) ∣ f.A := ⟨b^2-f.a*c,by unfold Binary.A; rw [hb',hc']; ring⟩
  have h9b : (9:ℤ) ∣ f.B := ⟨b*c-f.a*f.d,by unfold Binary.B; rw [hb',hc']; ring⟩
  have h9c : (9:ℤ) ∣ f.C := ⟨c^2-b*f.d,by unfold Binary.C; rw [hb',hc']; ring⟩
  have hdet : (81:ℤ) ∣ (3:ℤ)*D*m^2 := by
    rw [show (3:ℤ)*D*m^2=3*f.disc by rw [he]; ring,← f.det]
    exact dvd_sub ((mul_dvd_mul h9a h9c).mul_left 4 |>.trans (dvd_of_eq (by ring))) (by
      rw [sq]; exact mul_dvd_mul h9b h9b)
  obtain ⟨t,ht⟩ := h3
  have hdetN : 81 ∣ 3*D*m^2 := by exact_mod_cast hdet
  rw [ht,show 3*D*(3*t)^2=27*(D*t^2) by ring] at hdetN
  have hd : 3 ∣ D*t^2 := Nat.dvd_of_mul_dvd_mul_left (show 0 < 27 by decide) hdetN
  have htd := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hd).resolve_left hD)
  rw [ht]
  exact Nat.mul_dvd_mul (dvd_refl 3) htd

/-- Only prime factors of the original last Hessian coefficient can
survive in the minimal multiplier. -/
theorem Binary.supported_core (f : Binary) {D z : ℕ} (hf : f.Valid) (hz : 0 < z) (hD : 0 < D)
    (h4 : D%4=0 ∨ D%4=1) (hd : f.disc=(D:ℤ)*z^2) :
    ∃ m : ℕ, m ∣ z ∧ Core.Minimal D m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ f.C := by
  induction z using Nat.strong_induction_on generalizing f with
  | ind z ih =>
    by_cases hall : ∀ p : ℕ, p.Prime → p ∣ z → (p:ℤ) ∣ f.C
    · obtain ⟨m,hm,hmin⟩ := Core.Root.minimize (show Core.Root D z from ⟨f,hf,hd⟩) hD h4 hz
      exact ⟨m,hm,hmin,fun p hp hpm => hall p hp (hpm.trans hm)⟩
    push Not at hall
    obtain ⟨p,hp,⟨t,ht⟩,hn⟩ := hall
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hz)
    have htz : t < z := by rw [ht]; exact lt_mul_of_one_lt_left ht0 hp.one_lt
    have hco : IsCoprime (p:ℤ) f.C := by
      rw [Int.isCoprime_iff_nat_coprime]
      apply hp.coprime_iff_not_dvd.mpr
      exact fun h' => hn (Int.natAbs_dvd_natAbs.mp h')
    have h4t : D*t^2%4=0 ∨ D*t^2%4=1 := by
      have hh : t^2%4=0 ∨ t^2%4=1 := by
        rw [sq,Nat.mul_mod]
        have := Nat.mod_lt t (show 0 < 4 by decide)
        interval_cases t%4 <;> decide
      rw [Nat.mul_mod]
      rcases h4 with h|h <;> rcases hh with h'|h' <;> simp [h,h']
    have hf' : f.disc=((D*t^2:ℕ):ℤ)*p^2 := by rw [hd,ht]; push_cast; ring
    obtain ⟨g,hg,hc,h8,hn',_,he⟩ := f.descend hp.pos hf' h4t hco hf.1 hf.2.1 hf.2.2
    push_cast at hg
    obtain ⟨m,hm,hmin,hs⟩ := ih t htz g ⟨hc,h8,hn'⟩ ht0 hg
    rw [he] at hs
    exact ⟨m,hm.trans (by rw [ht]; exact dvd_mul_left _ _),hmin,hs⟩

/- A valid cubic whose discriminant is below 568 has one of three
discriminants. The other three Hessian candidates have a removable
factor of four. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem Binary.below_568 (f : Binary) {D : ℕ} (hf : f.Valid)
    (hD : 0 < D) (h4 : D%4=0 ∨ D%4=1) (hd : f.disc=D) (hs : D < 568) :
    D=229 ∨ D=316 ∨ D=469 := by
  have h4' : D%16 ≠ 4 := by
    intro hmod
    have he : f.disc=((D/4:ℕ):ℤ)*(2:ℤ)^2 := by omega
    have hw := f.square_witness (w:=2) (by decide) (show 0 < D/4 by omega) he (by omega)
      (f.coprime_two hf.1 hf.2.1) hf.1 hf.2.1 hf.2.2
    have := (hw.reduced_bounds (by omega)).1
    omega
  have w := f.witness hD hd hf.1 hf.2.1 hf.2.2
  have hcheck : (List.range 568).filter smallTest = [148,229,316,404,469,564] := by decide +kernel
  have hh : D ∈ (List.range 568).filter smallTest :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hs,w.small hs h4⟩
  rw [hcheck] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  omega

def ExcludedClass (D : ℕ) : Prop :=
  (D < 568 ∧ D ≠ 229 ∧ D ≠ 316 ∧ D ≠ 469) ∨
  (D%8=1 ∧ D < 961) ∨ (∃ v h : ℕ, Odd v ∧ D=2^h*v ∧ v < 71)

theorem Binary.not_excluded (f : Binary) {D : ℕ} (hf : f.Valid)
    (hD : 0 < D) (h4 : D%4=0 ∨ D%4=1) (hd : f.disc=D) : ¬ ExcludedClass D := by
  rintro (⟨hs,h1,h2,h3⟩|⟨h8,h961⟩|⟨v,h,hv,he,hl⟩)
  · have := f.below_568 hf hD h4 hd hs
    omega
  · exact (not_le.mpr h961) ((f.witness hD hd hf.1 hf.2.1 hf.2.2).split_bound h8)
  · exact (not_le.mpr hl) (f.odd_bound hd h4 hf.1 hf.2.1 hf.2.2 v h hv he)

def EscapePrime (p D z : ℕ) : Prop :=
  p.Prime ∧ p ∣ z ∧
  ((p=3 ∧ (3 ∣ D ∨ 9 ∣ z)) ∨ (3 < p ∧ ¬ Inert p D ∧ (p ∣ D → p^2 ∣ D)))

theorem Binary.escape_prime (f : Binary) {D z : ℕ} (hf : f.Valid) (hz : 0 < z) (hD : 0 < D)
    (h4 : D%4=0 ∨ D%4=1) (hd : f.disc=(D:ℤ)*z^2) (hs : ExcludedClass D) :
    ∃ p : ℕ, EscapePrime p D z ∧ (p:ℤ) ∣ f.C := by
  obtain ⟨m,hm,hmin,hc⟩ := f.supported_core hf hz hD h4 hd
  have hn : m ≠ 1 := by
    intro h
    obtain ⟨g,hg,he⟩ := hmin.root
    rw [h,Nat.cast_one,one_pow,mul_one] at he
    exact g.not_excluded hg hD h4 he hs
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨p,⟨hp,hdp.trans hm,?_⟩,hc p hp hdp⟩
  by_cases h3 : p=3
  · subst p
    exact Or.inl ⟨rfl,or_iff_not_imp_left.mpr fun h => (hmin.three_square hdp h).trans hm⟩
  have h2 : p ≠ 2 := fun he => hmin.odd.not_two_dvd_nat (he ▸ hdp)
  have hp2 := hp.two_le
  have hl : 3 < p := by omega
  exact Or.inr ⟨hl,hmin.noninert hp hl hdp,hmin.no_ramified hp hl hdp⟩

end Erdos699I3.Hessian

namespace Erdos699I3

/-- This obstruction is uniform in D, z and the removed sixth power.
The integer equations identify the discriminant with the given row. -/
theorem i3_hessian_class_prime {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ 229 ≤ e ∧
      3*j*(n-j)=(n-1)*(n.gcd j)^2*X ∧
      4*(n.gcd j)^2*X^3=d^4*e*(n-2)^2+12*X^2 ∧
      ∀ k z w : ℕ, e=k*z^2*w^6 → Odd w → ¬ 3 ∣ w → (k%4=0 ∨ k%4=1) →
        Hessian.ExcludedClass k → ∃ p : ℕ, Hessian.EscapePrime p k z := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hn := m.row
  have hn' : (n : ℤ) = (m.G:ℤ)*m.N := by exact_mod_cast m.row
  have hj' : (j : ℤ) = (m.G:ℤ)*m.J := by exact_mod_cast m.col
  rw [← m.gcd]
  refine ⟨a,d,e,m.X,hd,hn.trans (by rw [hN,mul_assoc]),ha,hl,?_,?_,?_⟩
  · zify [show j ≤ n by omega,show 1 ≤ n by omega]
    rw [hn',hj']
    linear_combination (m.G:ℤ)^2*m.left
  · rw [he]
    have hh := D.eqn
    have hm := D.mono
    zify [show 2 ≤ n by omega] at hh hm ⊢
    rw [hn']
    linear_combination (m.G:ℤ)^2*hh+hm
  · intro k z w hekw hw hw3 hk4 hs
    have hke : 0 < k*z^2*w^6 := by omega
    have hkz : 0 < k*z^2 := Nat.pos_of_mul_pos_right hke
    have hk0 : 0 < k := Nat.pos_of_mul_pos_right hkz
    have hz0 : 0 < z := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hkz)
    have hkz4 : k*z^2%4=0 ∨ k*z^2%4=1 := by
      have hh : z^2%4=0 ∨ z^2%4=1 := by
        rw [sq,Nat.mul_mod]
        have := Nat.mod_lt z (show 0 < 4 by decide)
        interval_cases z%4 <;> decide
      rw [Nat.mul_mod]
      rcases hk4 with h|h <;> rcases hh with h'|h' <;> simp [h,h']
    have hu : ¬ 3 ∣ f.d := by
      rw [hf,dvd_neg]
      exact fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)
    have hprim : f.UnitAt w := by
      intro q hq hqw _ hd'
      rw [hf,dvd_neg] at hd'
      have hd2 := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd'
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast hd2)
      exact hw.not_two_dvd_nat (hq2 ▸ hqw)
    have hd' : f.disc=((k*z^2:ℕ):ℤ)*w^6 := by rw [hnd,hekw]; push_cast; rfl
    obtain ⟨g,hg',_,hgd⟩ := f.sixth ⟨ho,h8,hc⟩ hu hd' hkz4 hw hw3 hprim
    push_cast at hgd
    obtain ⟨p,hp,_⟩ := g.escape_prime hg' hz0 hk0 hk4 hgd hs
    exact ⟨p,hp⟩

end Erdos699I3
