module

public import Erdos699.CubicU568Exclude
public import Erdos699.CubicDyadicSquare

/-!
# Power-of-two square multiples of the discriminant 568

An arbitrary dyadic twist gives three unit exponents and a fourth parameter
for the linear term in the square test. The same triple of exponents works
for all the prime-power components of any chosen positive modulus.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U568.Sieve

theorem dyadic_witness (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (he : e=568*4^k) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2)
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, ∃ x y p z : ℤ, Cong L (-x,y,0)
      (mul (mul (pow pi (a+k)) (pow u b)) (pow v c)) ∧
      Z x y=z ∧ z%8=1 ∧ 4*z^3-27*568*(F x y)^2+12*568*4^k*z=p^2 := by
  obtain ⟨g,hv',hd',ht',-,h8',-,p,hp'⟩ :=
    f.descend_dyadic_tests hv hd ht he (by decide) h8 hq hp
  obtain ⟨x,y,-,he',hz⟩ := Binary.rep568 hv' (by simpa using hd')
  have hf : F x y = -(2^(a+k):ℤ) := by
    rw [← ht',← he']
    simp [Binary.eval,F]
    ring
  obtain ⟨b,c,hbc⟩ := primitive_congruence hf hz h8' L hL
  refine ⟨b,c,x,y,p,g.C,hbc,hz,h8',?_⟩
  rw [hf,neg_sq]
  simpa only [Nat.cast_ofNat] using hp'

end Erdos699I3.Hessian.U568.Sieve
