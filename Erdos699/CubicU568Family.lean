module

public import Erdos699.CubicU568Projection
public import Erdos699.CubicU568Triples
public import Erdos699.CubicU568Dyadic
public import Erdos699.CubicU568Powers

/-!
# Excluding the entire family of discriminants 568 · 4^k

The three exponents and the extra power of four are unbounded. The common
modulus supplies a single set of exponents for both congruence arguments.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary
open Erdos699I3.Hessian.U568

/-- No nonnegative exponent of four gives an admissible discriminant. -/
theorem exclude_568_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 568*4^k := by
  intro he
  let m := Triples.modulus * Projection.M
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    Sieve.dyadic_witness f hv hd ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := Triples.restrict (a:=a+k) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  have hopt := Projection.square_options (a:=a+k) (b:=b) (c:=c) (k:=k) (x:=x) (y:=y) (p:=p)
    hr (hc.of_dvd (dvd_mul_left _ _)) hs
  rcases hopt with h|⟨h,s,hs',h'⟩
  · exact Dyadic.first (k:=k) (p:=p) h
  · exact Dyadic.second hs' h h'

end Erdos699I3.Hessian.Binary
