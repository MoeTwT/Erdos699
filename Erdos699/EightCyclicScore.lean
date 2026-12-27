module

public import OAI.NumberTheory.Beal.Cyclic.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two linear lower bounds for the hexagonal score at q = 3

Taking eighth powers removes the exponential and the square root at once.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape Real

private theorem linear_score {z r c : ℝ} (hz : 0 < z) (hc : 0 ≤ c)
    (hr : (r+1)^8 ≤ 81/z) : r*c ≤ score 3 (log z / 4) c c := by
  have hs : (√(3:ℝ))^8 = 81 := by
    rw [show 8 = 2*4 by decide, pow_mul, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have he : (exp (-(log z / 4) / 2) * √3)^8 = 81/z := by
    rw [mul_pow, hs, ← exp_natCast_mul, show (↑(8:ℕ) : ℝ) * (-(log z / 4) / 2) =
      -log z by norm_num; ring, exp_neg, exp_log hz, div_eq_mul_inv, mul_comm]
  have hl : r+1 ≤ exp (-(log z / 4) / 2) * √3 := by
    by_contra! h
    exact (pow_lt_pow_left₀ h (by positivity) (by decide : (8:ℕ) ≠ 0)).not_ge (hr.trans_eq he.symm)
  unfold score
  rw [show c*(2*c-c) = c^2 by ring, sqrt_sq hc]
  linarith only [mul_le_mul_of_nonneg_right hl hc]

theorem short_score {c : ℝ} (hc : 0 ≤ c) :
    (2/3:ℝ)*c ≤ score 3 (Shape.hex.weightLog true) c c := by
  exact linear_score (z:=4/3) (by norm_num) hc (by norm_num)

theorem long_score {c : ℝ} (hc : 0 ≤ c) :
    (4/15:ℝ)*c ≤ score 3 (Shape.hex.weightLog false) c c := by
  exact linear_score (z:=12) (by norm_num) hc (by norm_num)

end Erdos699.CyclicEight
