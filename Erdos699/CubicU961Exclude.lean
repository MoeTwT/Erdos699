module

public import Erdos699.CubicU961Rep
public import Erdos699.CubicU961Pi
public import Erdos699.CubicU961Factor
public import Erdos699.CubicU961Sieve

/-!
# Excluding the split discriminant 961

The normalized representative has form value twice the negative norm.
Removing the extra factor of two leaves precisely a−1 factors of π.
The modular unit theorem and the square obstruction apply to the same
direction of the representative.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace U961.Sieve

theorem primitive_congruence {a : ℕ} {x y : ℤ} (ho : Odd x)
    (hf : F x y = -(2^(a+1):ℤ)) (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, Cong L (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)) := by
  have hn : 2*norm (-x,y,0) = - F x y := by simp [norm,F]; ring
  rw [hf,neg_neg,_root_.pow_succ'] at hn
  have hx : Odd (-x) := by simp [ho]
  obtain ⟨w,hw,he⟩ := pi_factor (p:=(-x,y,0)) (a:=a) hx (by simpa using hx) (by omega)
  obtain ⟨b,c,hbc⟩ := unit_factor L hL w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

end U961.Sieve

/-- An admissible binary cubic of discriminant 961 cannot pass the square
tests in the distinguished direction, for any allowed exponent. -/
theorem Binary.not_961 (f : Binary) {a : ℕ} (hv : f.Valid) (hd : f.disc=961)
    (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*961)-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*961*(2^a:ℤ)^2+12*961*f.C=y^2) : False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨x,y,ho,hf,hz⟩ := Binary.rep961 hv hd
  have he : U961.Sieve.F x y= -(2^(a+1):ℤ) := hf.trans ht
  obtain ⟨b,c,hbc⟩ := U961.Sieve.primitive_congruence ho he U961.Sieve.modulus (by decide)
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  exact U961.Sieve.exclude (a:=a) (by omega) hbc hz h8 (p:=p)
    (by rw [he,neg_sq]; exact hp) hq

end Erdos699I3.Hessian
