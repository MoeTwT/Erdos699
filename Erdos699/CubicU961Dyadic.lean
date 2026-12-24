module

public import Erdos699.CubicU961Exclude
public import Erdos699.CubicDyadicSquare

/-!
# Dyadic multiples of the split order of discriminant 961

The exponent of the form increases to a+k on descent. The integral norm
removes one factor of two, giving exponent a+k−1 for π. The square test
retains the full multiplier in its linear term.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961.Sieve

theorem dyadic_witness (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (he : e=961*4^k) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2)
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, ∃ x y p z : ℤ, Cong L (-x,y,0)
      (mul (mul (pow pi (a+k-1)) (pow u b)) (pow v c)) ∧
      Z x y=z ∧ z%8=1 ∧ 4*z^3-27*961*(F x y)^2+12*961*4^k*z=p^2 := by
  obtain ⟨g,hv',hd',ht',-,h8',-,p,hp'⟩ :=
    f.descend_dyadic_tests hv hd ht he (by decide) h8 hq hp
  obtain ⟨x,y,ho,he',hz⟩ := Binary.rep961 hv' (by simpa using hd')
  have hf : F x y = -(2^(a+k):ℤ) := he'.trans ht'
  obtain ⟨b,c,hbc⟩ := primitive_congruence (a:=a+k-1) (y:=y) ho
    (by rw [show a+k-1+1=a+k by omega,hf]) L hL
  refine ⟨b,c,x,y,p,g.C,hbc,hz,h8',?_⟩
  rw [hf,neg_sq]
  simpa only [Nat.cast_ofNat] using hp'

end Erdos699I3.Hessian.U961.Sieve
