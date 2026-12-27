module

public import Erdos699.EightFourSymmetric
public import Erdos699.EightFourRealSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Domination by a Cauchy density

The estimate uses finite, symmetric intervals. It does not require
absolute convergence of any individual partial fraction.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Filter Topology MeasureTheory

set_option maxHeartbeats 1400000

theorem integral_density {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (∫ y in (0:ℝ)..T, lineDensity r y) = 2 * Real.arctan (T/r) := by
  have he (y : ℝ) : lineDensity r y = 2/r * (1+(y/r)^2)⁻¹ := by
    simp only [lineDensity,lineWeight,mul_inv,inv_div]
  simp only [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) hr.ne', integral_inv_one_add_sq,
    zero_div, Real.arctan_zero,sub_zero, smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem Mass.norm_le {f : ℝ → ℂ} {w : ℂ} {r C : ℝ} (hf : Mass f w)
    (hr : 0 < r) (hc : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C * lineDensity r y) :
    ‖w‖ ≤ 2*C := by
  have hcont : Continuous (lineDensity r) := by
    unfold lineDensity lineWeight
    refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
    positivity
  have ht : ∀ᶠ T in atTop, ‖symIntegral f T‖ ≤ Real.pi * (2*C) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have hu (y : ℝ) : ‖f y + f (-y)‖ ≤ 2*C * lineDensity r y := by
      refine (norm_add_le _ _).trans ((add_le_add (hb y) (hb (-y))).trans_eq ?_)
      rw [show lineDensity r (-y) = lineDensity r y by simp [lineDensity,lineWeight,neg_div]]
      ring
    refine (intervalIntegral.norm_integral_le_of_norm_le (g:=fun y => 2*C * lineDensity r y) hT
      (Filter.Eventually.of_forall fun y _ => hu y) ((continuous_const.mul hcont).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_density hr,mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.arctan_lt_pi_div_two (T/r)]) (by positivity)
  have h := le_of_tendsto hf.lim.norm ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at h
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp h

theorem sample_of_mass {f : ℝ → ℂ} {w : ℂ} {r : ℝ} (hf : Mass f w)
    (hr : 0 < r) : ∃ y : ℝ, ‖w‖ ≤ 4 * (‖f y‖ / lineDensity r y) := by
  by_contra! h
  have hb (y : ℝ) : ‖f y‖ ≤ (‖w‖/4) * lineDensity r y := by
    rw [← div_le_iff₀ (lineDensity_pos hr y)]
    linarith [h y]
  have hp : 0 ≤ ‖f 0‖ / lineDensity r 0 :=
    div_nonneg (norm_nonneg _) (lineDensity_pos hr _).le
  linarith [hf.norm_le hr (by positivity) hb,h 0]

end Erdos699.Peaks.Eight.FourPoint.Vertical
