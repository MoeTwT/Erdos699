module

public import Erdos699.CubicU837Dyadic
public import Erdos699.CubicU837Triples
public import Erdos699.CubicU837Projection
public import Erdos699.CubicU961Dyadic
public import Erdos699.CubicU961Triples
public import Erdos699.CubicU961Projection
public import Erdos699.CubicMorePowers

/-!
# Excluding all dyadic square multiples of 837 and 961

The same exponents provide the triple restriction and the square projection.
The two norm conventions give exponents a+k and a+k−1 respectively.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- No nonnegative k gives an admissible discriminant 837 · 4^k. -/
theorem exclude_837_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 837*4^k := by
  intro he
  let m := U837.Triples.modulus * U837.Projection.M
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    U837.Sieve.dyadic_witness f hv hd ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := U837.Triples.restrict (a:=a+k) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  have hopt := U837.Projection.square_options (a:=a+k) (b:=b) (c:=c) (k:=k)
    (x:=x) (y:=y) (p:=p) hr (hc.of_dvd (dvd_mul_left _ _)) hs
  rcases hopt with h|h
  · exact U837.Dyadic.first h
  · exact U837.Dyadic.second h

/-- For the split order, removing a factor of two from the form value
still leaves the norm exponent large enough for the triple restriction. -/
theorem exclude_961_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 961*4^k := by
  intro he
  let m := U961.Triples.modulus * U961.Projection.M
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    U961.Sieve.dyadic_witness f hv hd ha ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := U961.Triples.restrict (a:=a+k-1) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  have hopt := U961.Projection.square_options (a:=a+k-1) (b:=b) (c:=c) (k:=k)
    (x:=x) (y:=y) (p:=p) hr (hc.of_dvd (dvd_mul_left _ _)) hs
  rcases hopt with h|h
  · exact U961.Dyadic.first h
  · exact U961.Dyadic.second h

end Erdos699I3.Hessian.Binary
