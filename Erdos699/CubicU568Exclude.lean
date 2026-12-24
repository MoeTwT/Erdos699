module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicRepresentatives
public import Erdos699.CubicU568Pi
public import Erdos699.CubicU568Factor
public import Erdos699.CubicU568Sieve

/-!
# Excluding the discriminant 568

The odd Hessian value selects the simple factor at two. Exact removal of π
and reduction of the unit yield all three exponents of the modular sieve.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace U568.Sieve

theorem primitive_congruence {a : ℕ} {x y z : ℤ} (hf : F x y = -(2^a:ℤ))
    (hz : Z x y = z) (h8 : z%8=1) (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, Cong L (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)) := by
  have hn : norm (-x,y,0) = - F x y := by simp [norm,F]; ring
  rw [hf,neg_neg] at hn
  have ho : Odd (-x) := odd_first hz h8
  obtain ⟨w,hw,he⟩ := pi_factor (p:=(-x,y,0)) ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor L hL w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

theorem forbid {a : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a) (hf : F x y = -(2^a:ℤ))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*568*(2^a:ℤ)^2+12*568*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*568)-q^2) : False := by
  obtain ⟨b,c,hbc⟩ := primitive_congruence hf hz h8 modulus (by decide)
  exact Erdos699I3.Hessian.U568.Sieve.exclude ha hbc hz h8 (p:=p)
    (by rw [hf,neg_sq]; exact hp) hq

end U568.Sieve

/-- No binary cubic of discriminant 568 can give the two square conditions
in the distinguished direction of a bad pair. -/
theorem Binary.not_568 (f : Binary) {a : ℕ} (hv : f.Valid) (hd : f.disc=568)
    (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*568)-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*568*(2^a:ℤ)^2+12*568*f.C=y^2) : False := by
  obtain ⟨x,y,-,he,hz⟩ := Binary.rep568 hv hd
  have hf : U568.Sieve.F x y = -(2^a:ℤ) := by
    rw [← ht,← he]
    simp [Binary.eval,U568.Sieve.F]
    ring
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  exact U568.Sieve.forbid ha hf hz h8 hp hq

end Erdos699I3.Hessian
