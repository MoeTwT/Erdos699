module

public import Erdos699.EightLiftLine
public import Erdos699.EightPascalTightBudget

/-! # A joint upper bound for a family of parallel lines

The center may be used once across an arbitrary set of lines. Its
small-prime content is unavailable to the primes greater than seven.
The remaining axis weights still charge all four shared powers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset Residual Slots
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem reserve_center {P Z : ℕ} (hz : 0 < Z) (hc : Nat.Coprime P (720 * sharedMass n j))
    (hd : P ∣ Z * rest8 n j 4) :
    P * (360 * sharedMass n j) ≤ Z * rest8 n j 4 := by
  have hb : 0 < binaryLoss j ∧ binaryLoss j ≤ 2 := by
    unfold binaryLoss
    split <;> decide
  have ht : P * (720 * sharedMass n j) ∣ binaryLoss j * (Z * rest8 n j 4) := by
    apply hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hd _)
    rw [Nat.mul_left_comm]
    exact dvd_mul_of_dvd_right (terminal_sandwich hij hj hbad hr (by decide : 4 ≤ 8)).1 _
  have hu := Nat.le_of_dvd (Nat.mul_pos hb.1 (Nat.mul_pos hz (center_pos hij hj))) ht
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = P * (720 * sharedMass n j) := by ring
    _ ≤ _ := hu
    _ ≤ _ := Nat.mul_le_mul_right _ hb.2

theorem charged_bound {P Z D : ℕ} (hz : 0 < Z) (hc : Nat.Coprime P (720 * sharedMass n j))
    (hd : P ∣ Z * rest8 n j 4) (hD : D ∣ spareAxis n j * spareAxis n (n-j)) :
    (P * (360 * sharedMass n j))^9000000 * (2^874 * D)^1000000 <
      Z^9000000 * n^2750265 := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (reserve_center hij hj hbad hr hz hc hd) 9000000)).trans_lt ?_
  rw [mul_pow Z, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (tight_center hij hj hbad hr hD) (pow_pos hz _)

theorem parallel_bound {P : ℕ} {L : Finset ℕ} (hl : ∀ l ∈ L, l ≤ 14)
    (hc : Nat.Coprime P (720 * sharedMass n j)) (hd : P ∣ lines n j L * rest8 n j 4) :
    (P * (360 * sharedMass n j))^9000000 * (2^874 * sparePeaks n j)^1000000 <
      n^(9000000 * L.card + 2750265) := by
  refine (charged_bound hij hj hbad hr (lines_pos hij hj hbad L) hc hd
    (spare_peaks_dvd hij hj hbad hr)).trans_le ?_
  rw [pow_add, Nat.mul_comm 9000000, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (line_product_le hij hj hl) _)

end Erdos699.Peaks.Eight.LiftDigit
