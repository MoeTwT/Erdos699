module

public import Erdos699.CubicHessianInert

/-!
# A split prime is needed for a square discriminant

An odd inert prime can never account for the needed odd part if
the discriminant is a square. The only possible small ramified
prime, three, is treated separately.
-/

@[expose] public section
namespace Erdos699I3.Hessian

private theorem cube_injective {p : ℕ} [Fact p.Prime] (hp : p%3=2) {x y : ZMod p}
    (h : x^3=y^3) : x=y := by
  have hs : x^2=y^2 := by
    have hh := congrArg (fun a : ZMod p => a^(p/3+1)) h
    rw [← pow_mul,← pow_mul,show 3*(p/3+1)=p+1 by omega,pow_succ,pow_succ,
      ZMod.pow_card,ZMod.pow_card,← sq,← sq] at hh
    exact hh
  by_cases hx : x=0
  · rw [hx,zero_pow (by decide : 2 ≠ 0)] at hs
    exact hx.trans (eq_zero_of_pow_eq_zero hs.symm).symm
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  calc
    x^2*x = x^3 := by ring
    _ = y^3 := h
    _ = x^2*y := by rw [hs]; ring

private theorem minus_three {p : ℕ} (hp : p.Prime) (hl : 3 < p) (hr : p%3=2)
    (x y : ZMod p) (h : x^2+3*y^2=0) : y=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (x-y)^3=(2*y)^3 := by linear_combination (x-3*y)*h
  have hh := cube_injective hr he
  have hxy : x=3*y := by linear_combination hh
  rw [hxy] at h
  have h12 : (12:ZMod p)*y^2=0 := by linear_combination h
  have hn : (12:ZMod p) ≠ 0 := by
    rw [show (12:ZMod p)=(12:ℕ) by norm_num,Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    have h12' := (hp.dvd_mul.mp (show p ∣ 3*2^2 by exact hd))
    rcases h12' with h|h
    · exact (Nat.not_le.mpr hl) (Nat.le_of_dvd (by decide : 0 < 3) h)
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h12).resolve_left hn)

theorem Inert.square {p r : ℕ} (hp : p.Prime) (hl : 3 < p) (hr : p%3=2)
    (hu : ¬ p ∣ r) : Inert p (r^2) := by
  intro x y h
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hz
  have hh := minus_three hp hl hr x ((r:ZMod p)*y) (by linear_combination hz)
  have hr0 : (r:ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hh).resolve_left hr0)

namespace Binary

private theorem no_small_square (f : Binary) {a b : ℕ} (hf : f.Valid)
    (hd : f.disc=((2^a*3^b:ℕ):ℤ)^2) : False := by
  induction b using Nat.strong_induction_on generalizing f with
  | ind b ih =>
    by_cases hb : b ≤ 2
    · have hs : f.disc=(((3^b)^2:ℕ):ℤ)*((2^a:ℕ):ℤ)^2 := by rw [hd]; push_cast; ring
      have hm : (3^b)^2%4=1 := by interval_cases b <;> decide
      have hco : IsCoprime ((2^a:ℕ):ℤ) f.C := by
        push_cast
        exact (f.coprime_two hf.1 hf.2.1).pow_left
      have w := f.square_witness (by positivity) (by positivity) hs (Or.inr hm)
        hco hf.1 hf.2.1 hf.2.2
      have hl := (w.reduced_bounds (Or.inr hm)).1
      interval_cases b <;> norm_num at hl
    let t := b-1
    have ht : b=t+1 := by unfold t; omega
    have hstep : f.disc=(((2^a*3^t)^2:ℕ):ℤ)*3^2 := by rw [hd,ht,pow_succ]; push_cast; ring
    have h3 : 81 ∣ (2^a*3^t)^2 := pow_dvd_pow_of_dvd
      (dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 2 ≤ t by omega)) _) 2
    have hs : (2^a*3^t)^2%4=0 ∨ (2^a*3^t)^2%4=1 := by
      generalize 2^a*3^t=x
      rw [sq,Nat.mul_mod]
      have hh := Nat.mod_lt x (by decide : 0 < 4)
      interval_cases x%4 <;> decide
    rcases f.step hf Nat.prime_three (by decide) hstep (by omega) (fun _ => h3) hs with
      ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
    · exact ih t (by omega) g hg (by rw [hgd]; push_cast; rfl)
    let c := t-1
    have hc : t=c+1 := by unfold c; omega
    have hd' : g.disc=((2^a*3^c:ℕ):ℤ)^2 := by
      apply mul_left_cancel₀ (show ((3:ℕ):ℤ)^2 ≠ 0 by decide)
      rw [← hgd,hc,pow_succ]
      push_cast
      ring
    exact ih c (by omega) g hg hd'

/-- Every square discriminant of a valid cubic has a prime divisor
congruent to one modulo three. -/
theorem split_prime (f : Binary) (hf : f.Valid) {z : ℕ} (hz : 0 < z)
    (hd : f.disc=(z:ℤ)^2) : ∃ p : ℕ, p.Prime ∧ p ∣ z ∧ p%3=1 := by
  by_contra! hn
  obtain ⟨a,t,hto,hz'⟩ := Nat.exists_eq_two_pow_mul_odd hz.ne'
  obtain ⟨b,w,hw3,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hto.pos.ne' 3 (by decide)
  have hw := (Nat.odd_mul.mp (ht ▸ hto)).2
  let r := 2^a*3^b
  have hr : z=r*w := by rw [hz',ht]; unfold r; ring
  have hsq : f.disc=((r^2:ℕ):ℤ)*w^2 := by rw [hd,hr]; push_cast; ring
  have hm : r^2%4=0 ∨ r^2%4=1 := by
    rw [sq,Nat.mul_mod]
    have hh := Nat.mod_lt r (by decide : 0 < 4)
    interval_cases r%4 <;> decide
  have hi : ∀ p : ℕ, p.Prime → p ∣ w → 3 < p ∧ Inert p (r^2) := by
    intro p hp hpw
    have h2 : p ≠ 2 := by intro h; subst p; exact hw.not_two_dvd_nat hpw
    have h3 : p ≠ 3 := by intro h; subst p; exact hw3 hpw
    have hl : 3 < p := by have := hp.two_le; omega
    have hnot : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have hne := hn p hp (hpw.trans (by rw [hr]; exact dvd_mul_left _ _))
    refine ⟨hl,Inert.square hp hl (by omega) ?_⟩
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨g,hg,hgd⟩ := f.inert_descent hf hsq hm hw hi
  exact g.no_small_square (a:=a) (b:=b) hg (by rw [hgd]; unfold r; push_cast; rfl)

end Binary
end Erdos699I3.Hessian

namespace Erdos699I3

theorem i3_hessian_split_prime {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧ d^4*e=C ∧
      ∀ z : ℕ, e=z^2 → ∃ p : ℕ, p.Prime ∧ p ∣ z ∧ p%3=1 := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,?_⟩
  intro z hz
  have hz0 : 0 < z := by
    by_contra! h
    have hz' : z=0 := by omega
    rw [hz'] at hz
    omega
  exact f.split_prime ⟨ho,h8,hc⟩ hz0 (by rw [hnd,hz]; push_cast; rfl)

end Erdos699I3
