module

public import Erdos699.EightSix2061Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Outward rounding for the logarithmic costs at 3 and 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Real

theorem log_five_bounds :
    (1609437912:ℝ)/1000000000 ≤ log 5 ∧ log 5 ≤ (1609437913:ℝ)/1000000000 := by
  constructor
  · linarith only [Real.log_five_gt_d9]
  · linarith only [Real.log_five_lt_d9]

theorem log_three_upper : log 3 ≤ (1098612289:ℝ)/1000000000 := by
  have he : log 9 = 2 * log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]
    norm_num
  linarith only [Six2061.log_nine_bounds.2, he]

end Erdos699.Peaks.Eight.Hk.Next25
