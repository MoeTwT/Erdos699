module

public import Erdos699.CubicEdge

/-!
# Evaluating shifted polynomials with a fixed divisor

The identities in the two tables express their coefficients at n=1
and n=2 as multiples of the required powers of the falling factorial.
-/

@[expose] public section
namespace Erdos699I3.EdgePower

theorem div_term {d b z : ℤ} {u v s : ℕ} (h : d ∣ b*z) (x : ℤ)
    (hv : v ≤ s) (he : s ≤ u+v) :
    d^s ∣ b^s * (d^u * z^v * x) := by
  have hu : d^s ∣ d^u*(b*z)^v := by
    refine (pow_dvd_pow d he).trans ?_
    rw [pow_add]
    exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd h v)
  have ha : b^v ∣ b^s := pow_dvd_pow _ hv
  obtain ⟨t,ht⟩ := ha
  rw [ht,show b^v*t*(d^u*z^v*x) = d^u*(b*z)^v*(t*x) by ring]
  exact dvd_mul_of_dvd_left hu _

theorem div_add {d b f g : ℤ} (hf : d ∣ b*f) (hg : d ∣ b*g) : d ∣ b*(f+g) := by
  rw [mul_add]
  exact dvd_add hf hg

end Erdos699I3.EdgePower
