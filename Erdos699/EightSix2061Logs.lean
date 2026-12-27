module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed logarithm bounds for the three exceptional primes

The series for the half-logarithm is used at 1/3 and 1/15. Its
geometric tail controls the endpoints needed at the prime 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Real Finset

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

theorem log_two_bounds :
    (693147180 : ℝ) ≤ 1000000000 * log 2 ∧ 1000000000 * log 2 ≤ 693147181 := by
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

theorem log_nine_bounds :
    (2197224577 : ℝ) ≤ 1000000000 * log 9 ∧ 1000000000 * log 9 ≤ 2197224578 := by
  have he : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  constructor
  · linarith only [Real.log_three_gt_d9, he]
  · linarith only [Real.log_three_lt_d9, he]

theorem log_seven_bounds :
    (1945910149 : ℝ) ≤ 1000000000 * log 7 ∧ 1000000000 * log 7 ≤ 1945910150 := by
  have h₂ := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 13
  have h₂' := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 13
  have h₇ := Real.sum_range_le_log_div (x := 1/15) (by norm_num) (by norm_num) 5
  have h₇' := Real.log_div_le_sum_range_add (x := 1/15) (by norm_num) (by norm_num) 5
  rw [show ((1 + 1/3) / (1 - 1/3) : ℝ) = 2 by norm_num] at h₂ h₂'
  rw [show ((1 + 1/15) / (1 - 1/15) : ℝ) = 2^3/7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h₇ h₇'
  norm_num [sum_range_succ] at h₂ h₂' h₇ h₇'
  constructor
  · linarith only [h₂, h₇']
  · linarith only [h₂', h₇]

end Erdos699.Peaks.Eight.Six2061
