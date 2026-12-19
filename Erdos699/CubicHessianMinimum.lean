module

public import Erdos699.CubicHessianSplit

/-!
# The least square discriminant dividing a cubic discriminant

Reduction and prime-power descent make the exact Hessian minimum
available in the square case. The least root m is squarefree away
from three and has the representation m = u² + 27 v².
-/

@[expose] public section
namespace Erdos699I3.Hessian

def Root (m : ℕ) : Prop := ∃ f : Binary, f.Valid ∧ f.disc = (m:ℤ)^2

structure Minimal (m : ℕ) : Prop where
  pos : 0 < m
  root : Root m
  least : ∀ t : ℕ, t ∣ m → Root t → m ≤ t

theorem Root.minimize {z : ℕ} (h : Root z) (hz : 0 < z) :
    ∃ m : ℕ, m ∣ z ∧ Minimal m := by
  classical
  have hs : ∃ m : ℕ, m ∣ z ∧ Root m := ⟨z,dvd_refl _,h⟩
  obtain ⟨hd,hr⟩ := Nat.find_spec hs
  refine ⟨Nat.find hs,hd,Nat.pos_of_dvd_of_pos hd hz,hr,?_⟩
  intro t ht hrt
  exact Nat.find_min' hs ⟨ht.trans hd,hrt⟩

private theorem sq_four (r : ℕ) : r^2%4=0 ∨ r^2%4=1 := by
  rw [sq,Nat.mul_mod]
  have hh := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r%4 <;> decide

namespace Minimal

variable {m : ℕ} (hm : Minimal m)
include hm

theorem prime_C {p : ℕ} (hp : p.Prime) (hd : p ∣ m) (f : Binary)
    (hf : f.Valid) (he : f.disc=(m:ℤ)^2) : (p:ℤ) ∣ f.C := by
  by_contra h
  have hco : IsCoprime (p:ℤ) f.C := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply hp.coprime_iff_not_dvd.mpr
    exact fun h' => h (Int.natAbs_dvd_natAbs.mp h')
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm.pos)
  have hx : f.disc=((t^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [he,ht]; push_cast; ring
  obtain ⟨g,hg,hc,h8,hn,_⟩ := f.descend hp.pos hx (sq_four t) hco hf.1 hf.2.1 hf.2.2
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
  have h3 : p=3 → 81 ∣ (p*t)^2 := by
    intro h3
    subst p
    have h27 := (pow_dvd_pow 3 (show 3 ≤ k by omega)).trans hd
    rw [ht] at h27
    have htd : 3 ∣ t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h27
    exact pow_dvd_pow_of_dvd (Nat.mul_dvd_mul (dvd_refl 3) htd) 2
  obtain ⟨f,hf,he⟩ := hm.root
  have hstep : f.disc=(((p*t)^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [he,hmt]; push_cast; ring
  have hpd : p ∣ (p*t)^2 := dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0)
  rcases f.step hf hp hl hstep hpd h3 (sq_four _) with ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
  · exact (not_le.mpr hlt) (hm.least _ (by rw [hmt]; exact dvd_mul_left _ _)
      ⟨g,hg,by rw [hgd]; push_cast; rfl⟩)
  · have hd' : g.disc=(t:ℤ)^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.prime_iff_prime_int.mp hp).ne_zero)
      rw [← hgd]
      push_cast
      ring
    have hh := hm.least t (by rw [ht]; exact dvd_mul_left _ _) ⟨g,hg,hd'⟩
    exact (not_le.mpr (lt_trans (lt_mul_of_one_lt_left htp hp.one_lt) hlt)) hh

theorem prime_ABC {p : ℕ} (hp : p.Prime) (hd : p ∣ m) (f : Binary)
    (hf : f.Valid) (he : f.disc=(m:ℤ)^2) :
    (p:ℤ) ∣ f.A ∧ (p:ℤ) ∣ f.B ∧ (p:ℤ) ∣ f.C := by
  have hC := hm.prime_C hp hd f hf he
  have hB : (p:ℤ) ∣ f.B := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=2)
    rw [show f.B^2=4*f.A*f.C-3*(m:ℤ)^2 by rw [← he]; linarith only [f.det]]
    exact dvd_sub (hC.mul_left _) ((dvd_pow (show (p:ℤ) ∣ (m:ℤ) by exact_mod_cast hd)
      (by decide : 2 ≠ 0)).mul_left _)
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
    (hf : f.Valid) (he : f.disc=(m:ℤ)^2) :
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

theorem divides_direction (f : Binary) (hf : f.Valid) (he : f.disc=(m:ℤ)^2)
    (u v s t : ℤ) : (m:ℤ) ∣ (f.change u v s t).A := by
  rw [Binary.change_A]
  apply dvd_mul_of_dvd_right
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  obtain ⟨hA,hB,hC⟩ := hm.all_powers hp hd f hf he
  have hh := dvd_add (dvd_add (hA.mul_right (u^2)) ((hB.mul_right u).mul_right v))
    (hC.mul_right (v^2))
  simpa using Int.natAbs_dvd_natAbs.mpr hh

theorem representation : 31 ≤ m ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m=u^2+27*v^2 := by
  obtain ⟨f,hf,he⟩ := hm.root
  have hm0 := hm.pos
  have hmZ : 0 < (m:ℤ) := by omega
  have he' : f.disc=((m^2:ℕ):ℤ) := by rw [he]; push_cast; rfl
  have hm2 := pow_pos hm0 2
  have hm8 := Cover.odd_square hm.odd
  have hw := f.witness hm2 he' hf.1 hf.2.1 hf.2.2
  have hm31 : 31 ≤ m := by
    have h961 := hw.split_bound hm8
    by_contra! h
    have := Nat.pow_le_pow_left (show m ≤ 30 by omega) 2
    omega
  obtain ⟨u,v,s,t,hdet,hk,hb⟩ := f.reduce hm2 he'
  let g := f.change u v s t
  have hgn : g.Nonzero := f.change_nonzero hf.2.2 hdet
  have hge : g.disc=(m:ℤ)^2 := by simp [g,Binary.change_disc,hdet,he]
  have hg0 : 0 < g.A := hk
  have hga : g.A=(m:ℤ) := by
    have hdiv := hm.divides_direction f hf he u v s t
    have hlo : (m:ℤ) ≤ g.A := Int.le_of_dvd hg0 hdiv
    change g.A^2 ≤ ((m^2:ℕ):ℤ) at hb
    push_cast at hb
    nlinarith only [hmZ,hlo,hb]
  have hg := g.norm
  rw [hge,hga] at hg
  have hpm : (m:ℤ) ∣ g.P := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    exact ⟨4*m-27*g.a^2,by linear_combination -hg⟩
  obtain ⟨p,hp⟩ := hpm
  have hnorm : 4*(m:ℤ)=p^2+27*g.a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hmZ.ne')
    rw [hp] at hg
    linear_combination hg
  obtain ⟨y,hy⟩ := (show (2:ℤ) ∣ g.a from f.even_eval he' hf.1 hf.2.1 hm8 u v)
  rw [hy] at hnorm
  have h2 : (2:ℤ) ∣ p^2 := ⟨2*m-54*y^2,by linear_combination -hnorm⟩
  obtain ⟨x,hx⟩ := Int.prime_two.dvd_of_dvd_pow h2
  have hx0 : x ≠ 0 := by
    intro hx0
    have hgp := g.depressed hgn 0
    simp [hp,hx,hx0] at hgp
  have hy0 : y ≠ 0 := by
    intro hy0
    have hga' := hgn 1 0 (Or.inl one_ne_zero)
    simp [Binary.eval,hy,hy0] at hga'
  refine ⟨hm31,x.natAbs,y.natAbs,Int.natAbs_pos.mpr hx0,Int.natAbs_pos.mpr hy0,?_⟩
  zify
  rw [sq_abs,sq_abs]
  rw [hx] at hnorm
  linarith only [hnorm]

theorem prime_class {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : p=3 ∨ p%3=1 := by
  by_contra! h
  have hp2 : p ≠ 2 := by intro he; subst p; exact hm.odd.not_two_dvd_nat hd
  have h3 : 3 < p := by have := hp.two_le; omega
  have hne : ¬ 3 ∣ p := fun hd' => h.1
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd').symm
  have hp3 : ¬ p ∣ 3 := fun hd' => h.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd')
  obtain ⟨_,x,y,_,_,hr⟩ := hm.representation
  have hy : p ∣ y := by
    have hh : (p:ℤ) ∣ (x:ℤ)^2+3*(((3:ℕ)^2:ℕ):ℤ)*(y:ℤ)^2 := by
      rw [show (x:ℤ)^2+3*(((3:ℕ)^2:ℕ):ℤ)*(y:ℤ)^2=(m:ℤ) by rw [hr]; push_cast; ring]
      exact_mod_cast hd
    exact_mod_cast Inert.square hp h3 (by omega) hp3 x y hh
  have hx : p ∣ x := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [hr] at hd
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) 27)).mp hd
  have hp2d : p^2 ∣ m := by
    rw [hr]
    exact dvd_add (pow_dvd_pow_of_dvd hx _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy _) _)
  have := hm.power hp hp2d
  omega

end Minimal

theorem Binary.square_divisor (f : Binary) {z : ℕ} (hf : f.Valid) (hz : 0 < z)
    (hd : f.disc=(z:ℤ)^2) :
    ∃ m u v : ℕ, m ∣ z ∧ 31 ≤ m ∧ 0 < u ∧ 0 < v ∧ m=u^2+27*v^2 ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p=3 ∨ p%3=1) ∧
      ∀ p k : ℕ, p.Prime → p^k ∣ m → k ≤ 1 ∨ p=3 ∧ k ≤ 2 := by
  obtain ⟨m,hm,hmin⟩ := Root.minimize (show Root z from ⟨f,hf,hd⟩) hz
  obtain ⟨hl,u,v,hu,hv,hr⟩ := hmin.representation
  exact ⟨m,u,v,hm,hl,hu,hv,hr,fun _ hp hd' => hmin.prime_class hp hd',
    fun _ _ hp hd' => hmin.power hp hd'⟩

end Erdos699I3.Hessian

namespace Erdos699I3.Hessian

theorem Minimal.single_prime {m p a b : ℕ} (hm : Minimal m)
    (hp : p.Prime) (hd : m ∣ 2^a*p^b) : m=p := by
  have h := ((Nat.coprime_two_right.mpr hm.odd).pow_right a).dvd_of_dvd_mul_left hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp h
  have hl := hm.representation.1
  have hlim := hm.power hp (dvd_of_eq hk.symm)
  have hk1 : k=1 := by
    by_contra hne
    rcases (show k=0 ∨ p=3 ∧ k=2 by omega) with h|⟨h,h'⟩
    · rw [h,pow_zero] at hk
      omega
    rw [h,h'] at hk
    omega
  simpa [hk1] using hk

theorem Binary.square_prime (f : Binary) {p a b : ℕ} (hf : f.Valid)
    (hp : p.Prime) (hd : f.disc=((2^a*p^b:ℕ):ℤ)^2) :
    31 ≤ p ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p=u^2+27*v^2 := by
  have hp0 := hp.pos
  obtain ⟨m,hm,hmin⟩ := Root.minimize (show Root (2^a*p^b) from ⟨f,hf,hd⟩) (by positivity)
  rw [← hmin.single_prime hp hm]
  exact hmin.representation

end Erdos699I3.Hessian

namespace Erdos699I3

/-- In the single odd prime case the prime itself must be represented
by u² + 27 v², with both u and v positive. No exponent is bounded. -/
theorem i3_hessian_minimum {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧ d^4*e=C ∧
      (∀ z : ℕ, e=z^2 →
        ∃ r u v : ℕ, r ∣ z ∧ 31 ≤ r ∧ 0 < u ∧ 0 < v ∧ r=u^2+27*v^2 ∧
          (∀ p : ℕ, p.Prime → p ∣ r → p=3 ∨ p%3=1) ∧
          ∀ p k : ℕ, p.Prime → p^k ∣ r → k ≤ 1 ∨ p=3 ∧ k ≤ 2) ∧
      ∀ p h s : ℕ, p.Prime → e=(2^h*p^s)^2 →
        31 ≤ p ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p=u^2+27*v^2 := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hv : f.Valid := ⟨ho,h8,hc⟩
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,?_,?_⟩
  · intro z hz
    have hz0 : 0 < z := by
      by_contra! h
      rw [show z=0 by omega] at hz
      omega
    exact f.square_divisor hv hz0 (by rw [hnd,hz]; push_cast; rfl)
  · intro p h s hp hs
    exact f.square_prime (a:=h) (b:=s) hv hp (by rw [hnd,hs]; push_cast; rfl)

end Erdos699I3
