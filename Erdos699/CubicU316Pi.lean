module

public import Erdos699.CubicU316Ring

/-!
# Division by −θ−1 in the order of discriminant 316

The cubic modulo two is θ²(θ+1). An odd constant coefficient keeps
the element away from θ; the even norm then forces divisibility by −θ−1.
The quotient again has odd constant coefficient.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U316

private theorem pi_dvd {p : T} (ho : Odd p.1) (hn : (2:ℤ) ∣ norm p) :
    ∃ b : T, Odd b.1 ∧ p = mul pi b := by
  rcases p with ⟨x,y,z⟩
  change Odd x at ho
  have hh : (2:ℤ) ∣ norm (x,y,z) - x^2*(x+z-y) := by
    refine ⟨y^3+2*z^3-2*x*y^2+4*x^2*z+10*x*z^2-y^2*z-4*y*z^2-x*y*z,?_⟩
    simp only [norm]
    ring
  have hx := Int.odd_iff.mp ho
  have he : (2:ℤ) ∣ x^2*(x+z-y) := by omega
  obtain ⟨w,hw⟩ := (Int.prime_two.dvd_mul.mp he).resolve_left
    (fun h => by have := Int.prime_two.dvd_of_dvd_pow h; omega)
  refine ⟨(-x-2*w,-z,w), Int.odd_iff.mpr (by dsimp; omega),?_⟩
  simp [mul,pi]
  omega

theorem norm_pi : norm pi = 2 := by decide

/-- The entire norm-two part is a power of the displayed element π. -/
theorem pi_factor {p : T} {a : ℕ} (ho : Odd p.1) (hn : norm p = (2:ℤ)^a) :
    ∃ q : T, norm q = 1 ∧ p = mul (pow pi a) q := by
  induction a generalizing p with
  | zero =>
    rw [_root_.pow_zero] at hn
    exact ⟨p,hn,by rw [pow_zero,one_mul]⟩
  | succ a ih =>
    rw [_root_.pow_succ'] at hn
    obtain ⟨b,hbo,hb⟩ := pi_dvd ho ⟨_,hn⟩
    rw [hb,norm_mul,norm_pi] at hn
    obtain ⟨q,hq,hbq⟩ := ih hbo (by omega)
    refine ⟨q,hq,?_⟩
    rw [hb,hbq,pow_succ,mul_comm (pow pi a) pi,mul_assoc]

/-- The Hessian condition itself supplies the requisite odd coefficient. -/
theorem odd_first {x y z : ℤ} (he : 13*x^2+14*x*y+22*y^2=z) (hz : z%8=1) :
    Odd (-x) := by
  apply Int.odd_iff.mpr
  by_contra! hh
  obtain ⟨k,hk⟩ : (2:ℤ) ∣ x := by omega
  have hs : (2:ℤ) ∣ z := by
    refine ⟨26*k^2+7*x*y+11*y^2,?_⟩
    rw [← he,hk]
    ring
  omega

namespace Sieve

def F (x y : ℤ) : ℤ := x^3+x^2*y-4*x*y^2-2*y^3
def Z (x y : ℤ) : ℤ := 13*x^2+14*x*y+22*y^2

end Sieve
end Erdos699I3.Hessian.U316
