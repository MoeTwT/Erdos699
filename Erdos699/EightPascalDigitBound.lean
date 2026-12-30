module

public import Erdos699.EightPascalDigitCut
public import Erdos699.EightPascalCarry5102
public import Erdos699.EightPascalSignal5102
public import Erdos699.EightLiftPeaks5102

/-! # An obstruction on n alone, strengthened by the four peak columns

Any hypothetical failure needs a large product of prime powers that
fail the third-row digit test. The same bound retains the shared
parts of all four peaks read from any four selected columns.
-/

@[expose] public section
noncomputable section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Nine FlatThree.P87 LiftDigit
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option exponentiation.threshold 1000000000

private theorem fourth_dvd (n x : ℕ) : axisRest n x 4 ^ 9 ∣ remainder n x := by
  unfold axisRest remainder
  rw [← prod_pow]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (range_mono (by decide : 4 ≤ 8)))
  apply prod_dvd_prod_of_dvd
  intro s hs
  exact pow_dvd_pow _ ((by decide +kernel : ∀ k ∈ range 4, 9 ≤ axis k) s hs)

theorem center_dvd (n j : ℕ) : rest8 n j 4 ^ 9 ∣ both n j := by
  rw [rest8, mul_pow]
  exact Nat.mul_dvd_mul (fourth_dvd _ _) (fourth_dvd _ _)

private theorem remainder_pos {x : ℕ} (hx : 8 < x) (n : ℕ) : 0 < remainder n x := by
  apply prod_pos
  intro s hs
  have := mem_range.mp hs
  exact pow_pos (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (Aligned.part_dvd n x s))
    (Aligned.part_pos (by omega))) _

private theorem missing_pos (n : ℕ) : 0 < missingThird n := by
  apply prod_pos
  intro p hp
  dsimp only
  split
  · exact Nat.zero_lt_one
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem center_bound : rest8 n j 4 ^ 9000000 < n ^ 2750318 := by
  have hp : 0 < both n j := Nat.mul_pos (remainder_pos hij n) (remainder_pos (by omega) n)
  rw [show 9000000 = 9*1000000 by decide, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hp (center_dvd n j)) _).trans_lt
    (residual_budget hij hj hbad hr)

theorem missing_center :
    n * (120 * sharedMass n j) ≤ missingThird n * rest8 n j 4 := by
  have hp : 0 < both n j := Nat.mul_pos (remainder_pos hij n) (remainder_pos (by omega) n)
  have hc : 0 < rest8 n j 4 := Nat.pos_of_ne_zero fun h => by
    have := Nat.pos_of_dvd_of_pos (center_dvd n j) hp
    simp [h] at this
  have hb : 0 < binaryLoss j ∧ binaryLoss j ≤ 2 := by unfold binaryLoss; split <;> decide
  have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (missing_pos n) hb.1) hc)
    (digit_center hij hj hbad hr)
  have hn : n ≤ 3 * oddThird n := by unfold oddThird; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2 * (3 * oddThird n * (120 * sharedMass n j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
    _ = oddThird n * (720 * sharedMass n j) := by ring
    _ ≤ _ := hd
    _ ≤ missingThird n * 2 * rest8 n j 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb.2)
    _ = _ := by ring

theorem missing_bound :
    n^6249682 * (120 * sharedMass n j)^9000000 < missingThird n ^ 9000000 := by
  apply Nat.lt_of_mul_lt_mul_right (a := n^2750318)
  calc
    _ = (n * (120 * sharedMass n j))^9000000 := by
      rw [mul_pow n (120 * sharedMass n j), Nat.mul_right_comm, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_left (missing_center hij hj hbad hr) _
    _ < _ := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_left (center_bound hij hj hbad hr) (pow_pos (missing_pos n) _)

theorem missing_columns {a : ℕ → ℕ} (ha : ∀ p ∈ indices 8, a p ≤ slot n p) :
    n^6249682 * (120 * ∏ p ∈ indices 8, columnPower n j p (a p))^9000000 <
      missingThird n ^ 9000000 := by
  rw [column_product hij hj hbad (Or.inr (Or.inl hr)) ha]
  exact missing_bound hij hj hbad hr

theorem missing_row : n^6249682 < missingThird n ^ 9000000 := by
  have hs : 0 < sharedMass n j := prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _
  exact (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by decide) hs) _)).trans_lt
    (missing_bound hij hj hbad hr)

theorem shared_four : 4 ≤ sharedMass n j := by
  have he := shared_carry5102 hij hj hbad hr
  have ht := Nat.gcd_le_right 56 (show 0 < sharedMass n j from
    prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  unfold carryFactor at he
  split at he <;> split at he <;> omega

omit hbad in
/-- A test independent of j and of the support. The same c works
for every admissible second column of this row. -/
theorem digit_exclusion {c : ℕ} (hc : c^9000000 ≤ n^6249682)
    (hm : missingThird n ≤ 480 * c) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  have hs := shared_four hij hj hf hr
  apply (missing_bound hij hj hf hr).not_ge
  have hl : missingThird n ≤ c * (120 * sharedMass n j) := by
    rw [Nat.mul_comm c]
    exact hm.trans (Nat.mul_le_mul_right _ (by omega))
  refine (Nat.pow_le_pow_left hl _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ hc

end Erdos699.PascalBlock
