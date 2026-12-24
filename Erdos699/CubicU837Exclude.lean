module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicRepresentatives
public import Erdos699.CubicU837Pi
public import Erdos699.CubicU837Factor
public import Erdos699.CubicU837Sieve

/-!
# Excluding the discriminant 837

The odd Hessian value selects the simple factor at two. Exact removal of π
and reduction of the unit yield all three exponents of the modular sieve.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace U837.Sieve

theorem primitive_congruence {a : ℕ} {x y : ℤ} (ho : Odd x ∨ Odd y) (hf : F x y = -(2^a:ℤ))
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, Cong L (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)) := by
  have hn : norm (-x,y,0) = - F x y := by simp [norm,F]; ring
  rw [hf,neg_neg] at hn
  obtain ⟨w,hw,he⟩ := pi_factor ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor L hL w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

theorem forbid {a : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a) (ho : Odd x ∨ Odd y) (hf : F x y = -(2^a:ℤ))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*837*(2^a:ℤ)^2+12*837*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*837)-q^2) : False := by
  obtain ⟨b,c,hbc⟩ := primitive_congruence ho hf modulus (by decide)
  exact Erdos699I3.Hessian.U837.Sieve.exclude ha hbc hz h8 (p:=p)
    (by rw [hf,neg_sq]; exact hp) hq

end U837.Sieve

/-- No binary cubic of discriminant 837 can give the two square conditions
in the distinguished direction of a bad pair. -/
theorem Binary.not_837 (f : Binary) {a : ℕ} (hv : f.Valid) (hd : f.disc=837)
    (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*837)-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*837*(2^a:ℤ)^2+12*837*f.C=y^2) : False := by
  obtain ⟨x,y,ho,he,hz⟩ := Binary.rep837 hv hd
  have hf : U837.Sieve.F x y = -(2^a:ℤ) := by
    rw [← ht,← he]
    simp [Binary.eval,U837.Sieve.F]
    ring
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  exact U837.Sieve.forbid ha ho hf hz h8 hp hq

end Erdos699I3.Hessian
