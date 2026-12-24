module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicHessianPrimes

/-!
# Square conditions after removing a dyadic square from the discriminant

Removing 4^k preserves the final Hessian coefficient and raises the exponent
of the distinguished power by k. In the square test the cubic part uses the
new power, while the linear term retains the full multiplier 4^k.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- The modulus and exact square tests at a fixed Hessian value after descent. -/
def DyadicTests (E k A : ℕ) (z : ℤ) : Prop :=
  z%8 = 1 ∧
  (∃ q : ℤ, 64 ∣ z*(z^2+3*(E:ℤ)*4^k)-q^2) ∧
  (∃ p : ℤ, 4*z^3-27*(E:ℤ)*(2^A:ℤ)^2+12*(E:ℤ)*4^k*z=p^2)

/-- Exact preservation of the two necessary squares, for every dyadic
square divisor with an admissible remaining discriminant. -/
theorem descend_dyadic_tests (f : Binary) {a e E k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (he : e=E*4^k)
    (h4 : E%4=0 ∨ E%4=1) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    ∃ g : Binary, g.Valid ∧ g.disc=E ∧ g.d=-(2^(a+k):ℤ) ∧ g.C=f.C ∧
      DyadicTests E k (a+k) g.C := by
  have hw : (4:ℤ)^k = ((2:ℤ)^k)^2 := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  have he' : (e:ℤ) = (E:ℤ)*4^k := by exact_mod_cast he
  have hd' : f.disc = (E:ℤ)*((2^k:ℕ):ℤ)^2 := by
    rw [hd,he',hw]
    push_cast
    rfl
  have hc : IsCoprime ((2^k:ℕ):ℤ) f.C := by
    push_cast
    exact (f.coprime_two hv.1 hv.2.1).pow_left
  obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgC⟩ :=
    f.descend (by positivity : 0 < 2^k) hd' h4 hc hv.1 hv.2.1 hv.2.2
  refine ⟨g,⟨hgc,hg8,hgn⟩,hgd,?_,hgC,?_⟩
  · rw [hgt,ht,pow_add]
    push_cast
    ring
  rw [hgC]
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  refine ⟨h8,⟨q,?_⟩,⟨p,?_⟩⟩
  · rw [he',← mul_assoc 3] at hq
    exact hq
  · rw [he',hw] at hp
    rw [pow_add,hw]
    linear_combination hp

end Erdos699I3.Hessian.Binary
