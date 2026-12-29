module

public import Erdos699.ProjectedPowers
public import Erdos699.PeakDivisor
public import Erdos699.CenteredRatio

/-!
# A centered lower bound on the second index at six

The projected estimate controls the common divisor before the comparison
of the two binomial coefficients. Using the doubled midpoints at that
step keeps a strict shift of five quarters in the final bound.
-/

@[expose] public section
namespace Erdos699.Peaks.ProjectedPowers
open Slots

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

/-- Remove the common exponent 40 before comparing the two binomials. -/
theorem six_gcd_power {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (hn : 2^100000000 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    (6 * Nat.gcd (n.choose 6) (n.choose j))^25000 ≤ n^55763 := by
  have hsup (p : ℕ) (hp : p.Prime) (hd : p ∣ 6) : p < 6 := by
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    exact lt_of_le_of_ne this (fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp))
  have hg := Nat.le_of_dvd (mass_pos n 6)
    (PeakDivisor.dvd_mass (by decide) (by clear hn; omega) (dvd_refl 6) hsup hbad)
  apply (Nat.pow_le_pow_iff_left (by decide : 40 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  exact (Nat.pow_le_pow_left hg 1000000).trans (six_mass hn)

/-- Compare the doubled midpoints of the two six-term products. -/
theorem six_centered {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (hn : 2^100000000 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    6^25000 * (2*n-5)^150000 ≤ n^55763 * (2*j-5)^150000 := by
  have hg := six_gcd_power hij hj hn hbad
  clear hn
  have hc := Nat.mul_le_mul_left 6 (CenteredRatio.gcd_lower hij.le (by omega : j ≤ n))
  rw [show 2*n+1-6 = 2*n-5 by omega, show 2*j+1-6 = 2*j-5 by omega, ← Nat.mul_assoc] at hc
  have h := Nat.pow_le_pow_left hc 25000
  rw [mul_pow, mul_pow (6 * Nat.gcd (n.choose 6) (n.choose j)), ← pow_mul, ← pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hg)

private theorem shift {n A x y z k l : ℕ} (ha : 0 < A) (hk : k+l ≠ 0)
    (hxy : A * x^(k+l) ≤ n^l * y^(k+l)) (hz : 4*n*y < x*z) :
    4^(k+l) * A * n^k < z^(k+l) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=n^l * y^(k+l))
  calc
    4^(k+l) * A * n^k * (n^l * y^(k+l)) = A * (4*n*y)^(k+l) := by
      rw [mul_pow, mul_pow, pow_add n]
      ac_rfl
    _ < A * (x*z)^(k+l) := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hz hk) ha
    _ = A * x^(k+l) * z^(k+l) := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ n^l * y^(k+l) * z^(k+l) := Nat.mul_le_mul_right _ hxy
    _ = z^(k+l) * (n^l * y^(k+l)) := Nat.mul_comm _ _

/-- The strict shift uses only the first-half condition after centering. -/
theorem six_shifted_edge {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (hn : 2^100000000 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    4^150000 * 6^25000 * n^94237 < (4*j-5)^150000 := by
  have hc := six_centered hij hj hn hbad
  clear hn
  apply shift (k:=94237) (l:=55763) (pow_pos (by decide : 0 < 6) 25000) (by decide) hc
  have he : 4*n*(2*j-5) + 10*(n-2*j) + 25 = (2*n-5)*(4*j-5) := by
    zify [show 5 ≤ 2*j by omega, show 5 ≤ 2*n by omega, show 5 ≤ 4*j by omega,
      show 2*j ≤ n by omega]
    ring
  omega

/-- A lower bound on the second index for large rows at six. -/
theorem six_edge {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (hn : 2^100000000 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    6^25000*n^94237 ≤ j^150000 := by
  have hs := six_shifted_edge hij hj hn hbad
  clear hn
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 4) 150000)
  rw [← Nat.mul_assoc, ← mul_pow]
  exact hs.le.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

end Erdos699.Peaks.ProjectedPowers
