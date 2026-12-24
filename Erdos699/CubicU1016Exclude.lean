module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicU1016Rep
public import Erdos699.CubicU1016Pi
public import Erdos699.CubicU1016Factor
public import Erdos699.CubicU1016Sieve

/-!
# Excluding the discriminant 1016

The odd Hessian value selects the simple factor at two. Exact removal of π
and reduction of the unit yield all three exponents of the modular sieve.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace U1016.Sieve

theorem primitive_congruence {a : ℕ} {x y : ℤ} (ho : Odd (-x)) (hf : F x y = -(2^a:ℤ))
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, Cong L (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)) := by
  have hn : norm (-x,y,0) = - F x y := by simp [norm,F]; ring
  rw [hf,neg_neg] at hn
  obtain ⟨w,hw,he⟩ := extract_pi (p:=(-x,y,0)) ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor L hL w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

theorem forbid {a : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a) (ho : Odd (-x)) (hf : F x y = -(2^a:ℤ))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*1016*(2^a:ℤ)^2+12*1016*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*1016)-q^2) : False := by
  obtain ⟨b,c,hbc⟩ := primitive_congruence ho hf modulus (by decide)
  exact Erdos699I3.Hessian.U1016.Sieve.exclude ha hbc hz h8 (p:=p)
    (by rw [hf,neg_sq]; exact hp) hq

end U1016.Sieve

/-- No binary cubic of discriminant 1016 can give the two square conditions
in the distinguished direction of a bad pair. -/
theorem Binary.not_1016 (f : Binary) {a : ℕ} (hv : f.Valid) (hd : f.disc=1016)
    (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*1016)-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*1016*(2^a:ℤ)^2+12*1016*f.C=y^2) : False := by
  obtain ⟨x,y,he,hz⟩ := Binary.rep1016 hv hd
  have hf : U1016.Sieve.F x y = -(2^a:ℤ) := he.trans ht
  have ho : Odd (-x) := by
    rw [Int.odd_iff]
    have hxx : (2:ℤ) ∣ x^2-x := by
      rcases (show (2:ℤ) ∣ x ∨ 2 ∣ x-1 by omega) with h|h
      · rw [sq]; exact dvd_sub (h.mul_right _) h
      rw [show x^2-x=x*(x-1) by ring]
      exact h.mul_left _
    rw [show 12*x*y=12*(x*y) by ring] at hz
    omega
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  exact U1016.Sieve.forbid ha ho hf hz h8 hp hq

end Erdos699I3.Hessian
