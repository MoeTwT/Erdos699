module

public import Erdos699.EightFourRealLines
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quadratic decay along a vertical line

Concavity of the logarithm gives each pole its own contribution to the
decay exponent. The constants below use the actual pole distances.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Finset

set_option maxHeartbeats 400000

private theorem weighted_log {a u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : 0 ≤ u) :
    a * Real.log (1 + u) ≤ Real.log (1 + a*u) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + u ∈ Set.Ioi (0 : ℝ) from add_pos_of_pos_of_nonneg zero_lt_one hu)
    (show 1 ∈ Set.Ioi (0 : ℝ) from zero_lt_one) ha (sub_nonneg.mpr ha')
    (show a + (1-a) = 1 by ring)
  simpa only [smul_eq_mul, Real.log_one, mul_zero, add_zero,
    show a * (1 + u) + (1-a) * 1 = 1 + a*u by ring] using h

private theorem line_norm_sq {q t : ℝ} (y : ℝ) (h : q-t ≠ 0) :
    ‖linePoint q y - (t : ℂ)‖ ^ 2 = (q-t)^2 * (1 + (y/(q-t))^2) := by
  have he := line_distance q t y 0
  rw [show linePoint t 0 = (t : ℂ) by simp [linePoint], sub_zero] at he
  rw [he, mul_add, mul_one, ← mul_pow, mul_div_cancel₀ y h]

private theorem line_norm_pos {q t : ℝ} (y : ℝ) (h : q-t ≠ 0) :
    0 < ‖linePoint q y - (t : ℂ)‖ := by
  have hs : 0 < ‖linePoint q y - (t : ℂ)‖ ^ 2 := by
    rw [line_norm_sq y h]
    exact mul_pos (sq_pos_of_ne_zero h) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  exact lt_of_le_of_ne (norm_nonneg _) (fun hz => by rw [← hz] at hs; simp at hs)

theorem line_log_pole {q t r : ℝ} (y : ℝ) (hr : 0 < r) (hd : r ≤ |q-t|) :
    2 * Real.log |q-t| + (r/(q-t))^2 * Real.log (1+(y/r)^2) ≤
      2 * Real.log ‖linePoint q y - (t : ℂ)‖ := by
  have h : q-t ≠ 0 := abs_pos.mp (hr.trans_le hd)
  have ha : (r/(q-t))^2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_ne_zero h), ← sq_abs (q-t)]
    exact pow_le_pow_left₀ hr.le hd _
  have hw := weighted_log (sq_nonneg _) ha (sq_nonneg (y/r))
  rw [← mul_pow, mul_comm (r/(q-t)), div_mul_div_cancel₀ hr.ne'] at hw
  have he := congrArg Real.log (line_norm_sq y h)
  rw [Real.log_mul (pow_ne_zero _ h)
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne', Real.log_pow, Real.log_pow] at he
  simp only [Nat.cast_ofNat] at he
  rw [Real.log_abs, he]
  exact add_le_add_right hw _

/-- The log of the fixed part of the denominator on a vertical line. -/
def poleRate (q : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) : ℝ :=
  ∑ i, (m i : ℝ) * Real.log |q - t i|

/-- A lower bound on the complete four-pole denominator, with any admissible
integer exponent. -/
theorem line_denominator (q y r : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : ℕ)
    (hr : 0 < r) (hd : ∀ i, r ≤ |q-t i|)
    (hL : 2 * (L : ℝ) ≤ ∑ i, (m i : ℝ) * (r/(q-t i))^2) :
    Real.exp (poleRate q t m) * (1 + (y/r)^2) ^ L ≤
      ‖∏ i, (linePoint q y - (t i : ℂ)) ^ m i‖ := by
  have hp (i : Fin 4) : 0 < ‖linePoint q y - (t i : ℂ)‖ :=
    line_norm_pos y (abs_pos.mp (hr.trans_le (hd i)))
  have hw : 1 ≤ 1 + (y/r)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hw' := zero_lt_one.trans_le hw
  rw [norm_prod]
  simp only [norm_pow]
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (pow_pos hw' _))
    (prod_pos (fun i _ => pow_pos (hp i) _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hw' _).ne', Real.log_exp, Real.log_pow,
    Real.log_prod (fun i _ => (pow_pos (hp i) _).ne'), poleRate]
  simp only [Real.log_pow]
  have H : 2 * (∑ i, (m i : ℝ) * Real.log |q-t i|) +
      (∑ i, (m i : ℝ) * (r/(q-t i))^2) * Real.log (1 + (y/r)^2) ≤
      2 * (∑ i, (m i : ℝ) * Real.log ‖linePoint q y - (t i : ℂ)‖) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    have h := mul_le_mul_of_nonneg_left (line_log_pole y hr (hd i)) (Nat.cast_nonneg (m i))
    linarith only [h]
  have hl := mul_le_mul_of_nonneg_right hL (Real.log_nonneg hw)
  linarith only [hl, H]

end Erdos699.Peaks.Eight.FourPoint
