module

public import Erdos699.CubicHessianCore
public import Erdos699.CubicHessianMinimum

/-!
# Discriminants with a single odd prime factor

If disc F = 2^h p^s for a prime p greater than three, then p is at
least 29. An odd exponent s requires p at least 71. For even s the
prime itself must be represented by a specified binary quadratic form.
-/

@[expose] public section
namespace Erdos699I3.Hessian

def FormEight (m : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (m=u^2+54*v^2 ∨ m=2*u^2+27*v^2)

private theorem eight_of_norm {m q r a : ℕ} (hq : 0 < q) (hr : 0 < r) (ha : 0 < a)
    (hq2 : q^2 ≤ 8) (he : 4*m*q^3=r^2+27*8*a^2) : FormEight m := by
  have hq3 : q ≤ 2 := by nlinarith only [hq,hq2]
  have hr2 : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ r^2 by
    rw [mul_assoc 4] at he
    omega)
  obtain ⟨b,hb⟩ := hr2
  rw [hb,mul_pow] at he
  have hb0 : 0 < b := by omega
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl
  · exact ⟨b,a,hb0,ha,Or.inl (by nlinarith only [he])⟩
  have h : 8*m=b^2+54*a^2 := by nlinarith only [he]
  obtain ⟨c,hc⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ b^2 by omega)
  rw [hc,mul_pow] at h
  have h2 : 4*m=2*c^2+27*a^2 := by omega
  obtain ⟨v,hv⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^2 by omega)
  rw [hv,mul_pow] at h2
  have h3 : 2*m=c^2+54*v^2 := by omega
  obtain ⟨u,hu⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ c^2 by omega)
  rw [hu,mul_pow] at h3
  exact ⟨u,v,by omega,by omega,Or.inr (by omega)⟩

theorem Core.Minimal.eight {m : ℕ} (hm : Core.Minimal 8 m) : 29 ≤ m ∧ FormEight m := by
  obtain ⟨q,r,a,hq,hr,ha,hb,he,_⟩ := hm.norm
  have h := eight_of_norm hq hr ha hb he
  refine ⟨?_,h⟩
  obtain ⟨u,v,hu,hv,h'⟩ := h
  have hu2 := Nat.pow_le_pow_left (show 1 ≤ u by omega) 2
  have hv2 := Nat.pow_le_pow_left (show 1 ≤ v by omega) 2
  omega

theorem Binary.eight_prime (f : Binary) {p a b : ℕ} (hf : f.Valid)
    (hp : p.Prime) (hd : f.disc=8*((2^a*p^b:ℕ):ℤ)^2) : 29 ≤ p ∧ FormEight p := by
  have hp0 := hp.pos
  obtain ⟨m,hm,hmin⟩ := Core.Root.minimize (show Core.Root 8 (2^a*p^b) from ⟨f,hf,hd⟩)
    (by decide) (by decide) (by positivity)
  have h := ((Nat.coprime_two_right.mpr hmin.odd).pow_right a).dvd_of_dvd_mul_left hm
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp h
  have hl := hmin.eight.1
  have hlim := hmin.power hp (dvd_of_eq hk.symm)
  have hk1 : k=1 := by
    by_contra hne
    rcases (show k=0 ∨ p=3 ∧ k=2 by omega) with h|⟨h,h'⟩
    · rw [h,pow_zero] at hk
      omega
    rw [h,h'] at hk
    omega
  rw [hk1,pow_one] at hk
  exact hk ▸ hmin.eight

def OnePrime (p h s : ℕ) : Prop :=
  29 ≤ p ∧ ¬ 6 ∣ s ∧ (Odd s → 71 ≤ p) ∧
    (Even s → Even h → 31 ≤ p ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p=u^2+27*v^2) ∧
    (Even s → Odd h → FormEight p)

private theorem Binary.one_prime_aux (f : Binary) {p h s : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hf : f.Valid) (h6 : ¬ 6 ∣ s) (hd : f.disc=((2^h*p^s:ℕ):ℤ))
    (hm : 2^h*p^s%8=0 ∨ 2^h*p^s%8=1 ∨ 2^h*p^s%8=5) : OnePrime p h s := by
  have hpo := hp.odd_of_ne_two (by omega)
  have hs : Odd s → 71 ≤ p := by
    rintro ⟨r,hr⟩
    have he : 2^h*p^s=2^h*p*(p^r)^2 := by rw [hr,pow_succ,mul_comm 2 r,pow_mul]; ring
    have hd' : f.disc=((2^h*p:ℕ):ℤ)*((p^r:ℕ):ℤ)^2 := by rw [hd,he]; push_cast; rfl
    have hmod : 2^h*p^s%8=2^h*p%8 := by
      rw [he,Nat.mul_mod,Cover.odd_square (hpo.pow (n:=r)),mul_one,Nat.mod_mod]
    have hret : Retained (p^r) (2^h*p) := by
      intro q hq hqp
      have hqp' := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      subst q
      exact ⟨by omega,dvd_mul_left _ _,by omega⟩
    have hb := f.cube_bounds hf hd' (by positivity) (by omega) hret
    exact hb.2.2.2 p h hpo rfl
  have heven : Even s → Even h → 31 ≤ p ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p=u^2+27*v^2 := by
    rintro ⟨r,hr⟩ ⟨t,ht'⟩
    apply f.square_prime (a:=t) (b:=r) hf hp
    rw [hd,hr,ht',pow_add,pow_add]
    push_cast
    ring
  have hodd : Even s → Odd h → 29 ≤ p ∧ FormEight p := by
    rintro ⟨r,hr⟩ ⟨t,ht'⟩
    have ht0 : t ≠ 0 := by
      intro hu
      subst t
      norm_num at ht'
      have hpas := Nat.odd_iff.mp (hpo.pow (n:=s))
      rw [ht'] at hm
      norm_num at hm
      omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    apply f.eight_prime (a:=b) (b:=r) hf hp
    rw [hd,hr,show h=b+b+3 by omega,pow_add,pow_add,pow_add]
    push_cast
    ring
  refine ⟨?_,h6,hs,heven,fun h h' => (hodd h h').2⟩
  rcases Nat.even_or_odd s with hse|hso
  · rcases Nat.even_or_odd h with hhe|hho
    · have := (heven hse hhe).1
      omega
    exact (hodd hse hho).1
  have := hs hso
  omega

/-- The same restrictions hold after removing arbitrary sixth powers
coprime to six, even if the removed factor itself contains p. -/
theorem Binary.one_prime (f : Binary) {p h s a w : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hf : f.Valid) (ht : f.d = -(2^a:ℤ)) (hd : f.disc=((2^h*p^s*w^6:ℕ):ℤ))
    (hw : Odd w) (hw3 : ¬ 3 ∣ w)
    (hm : 2^h*p^s*w^6%8=0 ∨ 2^h*p^s*w^6%8=1 ∨ 2^h*p^s*w^6%8=5) : OnePrime p h s := by
  have hpo := hp.odd_of_ne_two (by omega)
  have h3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have h6 : ¬ 6 ∣ s := by
    rintro ⟨r,hr⟩
    have hd' : f.disc=(((2:ℕ)^h:ℕ):ℤ)*((p^r*w:ℕ):ℤ)^6 := by
      rw [hd,hr,mul_comm 6 r,pow_mul]
      push_cast
      ring
    have hco : ¬ 3 ∣ p^r*w := fun h =>
      h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_right hw3))
    have := (f.sixth_constraints hf ht (by positivity) hd' (hpo.pow.mul hw) hco).2.1
      1 h (by decide) (by simp)
    omega
  have hmod : 2^h*p^s*w^6%8=2^h*p^s%8 := by
    rw [show w^6=(w^3)^2 by ring,Nat.mul_mod,Cover.odd_square (hw.pow (n:=3)),mul_one,Nat.mod_mod]
  have hu : ¬ 3 ∣ f.d := by
    rw [ht,dvd_neg]
    exact fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)
  have hprim : f.UnitAt w := by
    intro q hq hqw _ hd'
    rw [ht,dvd_neg] at hd'
    have hd2 := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd'
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast hd2)
    exact hw.not_two_dvd_nat (hq2 ▸ hqw)
  have hd' : f.disc=((2^h*p^s:ℕ):ℤ)*w^6 := by rw [hd]; push_cast; rfl
  obtain ⟨g,hg,_,hgd⟩ := f.sixth hf hu hd' (by omega) hw hw3 hprim
  exact g.one_prime_aux hp hl hg h6 hgd (by omega)

end Erdos699I3.Hessian

namespace Erdos699I3

/-- The normalized discriminant is pinned down by two integer equations
in n and j. The restriction on p is uniform in the row and all exponents. -/
theorem i3_hessian_one_prime {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ 229 ≤ e ∧
      3*j*(n-j)=(n-1)*(n.gcd j)^2*X ∧
      4*(n.gcd j)^2*X^3=d^4*e*(n-2)^2+12*X^2 ∧
      ∀ p h s w : ℕ, p.Prime → 3 < p → Odd w → ¬ 3 ∣ w →
        e=2^h*p^s*w^6 → Hessian.OnePrime p h s := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  have hmm := D.mod_eight hN8 m.oddX
  have hr : e%8=0 ∨ e%8=1 ∨ e%8=5 := by
    have hs : m.G^2%8 = 0 ∨ m.G^2%8 = 1 ∨ m.G^2%8 = 4 := by
      have h : m.G^2%8 = (m.G%8)^2%8 := by rw [sq,Nat.mul_mod,sq]
      rw [h]
      have hh := Nat.mod_lt m.G (by decide : 0 < 8)
      interval_cases m.G%8 <;> decide
    rcases hd with rfl|rfl <;> norm_num at he <;> omega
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
  · intro p h s w hp hp3 hwo hw3 hkw
    exact f.one_prime hp hp3 ⟨ho,h8,hc⟩ hf (hnd.trans (by rw [hkw])) hwo hw3 (hkw ▸ hr)

end Erdos699I3
