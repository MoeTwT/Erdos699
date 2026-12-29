module

public import Erdos699.EightJointRays

/-!
# Common divisors of two exceptional columns

Taking the quotient by a common divisor produces a ray whose larger
entry is the quotient of the larger column. In particular, the greatest
common divisor satisfies the same bound without any auxiliary parameters.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm

set_option Elab.async false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1000000000

variable {n j k d : ℕ}

theorem ratio_divisor (h : Fails n j) (h' : Fails n k) (hlt : j < k)
    (hj : d ∣ j) (hk : d ∣ k) :
    n^4071909 * d^36000000 < k^36000000 ∧ n * d^9 < k^9 := by
  obtain ⟨a,rfl⟩ := hj
  obtain ⟨b,rfl⟩ := hk
  have hp : 0 < d*a := Nat.zero_lt_of_lt h.1
  have hd := Nat.pos_of_mul_pos_right hp
  have ha := Nat.pos_of_mul_pos_left hp
  have hab : a ≤ b := le_of_mul_le_mul_left hlt.le hd
  have he : a*(d*b) = b*(d*a) := by ring
  rw [Nat.mul_comm d b, mul_pow, mul_pow]
  exact ⟨Nat.mul_lt_mul_of_pos_right (ratio_mass h h' hlt ha hab he) (pow_pos hd _),
    Nat.mul_lt_mul_of_pos_right (ratio_ninth h h' hlt ha hab he) (pow_pos hd _)⟩

theorem ratio_gcd (h : Fails n j) (h' : Fails n k) (hlt : j < k) :
    n^4071909 * (Nat.gcd j k)^36000000 < k^36000000 ∧ n * (Nat.gcd j k)^9 < k^9 :=
  ratio_divisor h h' hlt (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

end Erdos699.Peaks.Eight.JointForm
