module

public import Erdos699.EightFourRealLines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cayley coordinates for the vertical-line integral

Use z = (R + iy)/(R − iy) on the unit circle. The squared chordal
distance is expressed exactly in the two real heights.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset

set_option maxHeartbeats 450000

def cayley (R y : ℝ) : ℂ := linePoint R y / linePoint R (-y)

def lineWeight (R y : ℝ) : ℝ := 1 + (y/R)^2

theorem lineWeight_pos (R y : ℝ) : 0 < lineWeight R y :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

private theorem real_axis_ne {R : ℝ} (hR : R ≠ 0) (y : ℝ) : linePoint R y ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  exact hR (by simpa [linePoint] using h')

private theorem axis_sq {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    ‖linePoint R y‖^2 = R^2 * lineWeight R y := by
  rw [lineWeight, mul_add, mul_one, ← mul_pow, mul_div_cancel₀ _ hR, Complex.sq_norm,
    Complex.normSq_apply]
  simp [linePoint, sq]

private theorem axis_neg_sq {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    ‖linePoint R (-y)‖^2 = R^2 * lineWeight R y := by
  rw [axis_sq hR, lineWeight, lineWeight, neg_div, neg_sq]

theorem norm_cayley {R : ℝ} (hR : R ≠ 0) (y : ℝ) : ‖cayley R y‖ = 1 := by
  rw [cayley, norm_div]
  have he : ‖linePoint R y‖ = ‖linePoint R (-y)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((axis_sq hR y).trans (axis_neg_sq hR y).symm)
  rw [he, div_self (norm_ne_zero_iff.mpr (real_axis_ne hR _))]

theorem cayley_one_sq {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    ‖1 + cayley R y‖ ^ 2 = 4 / lineWeight R y := by
  have he : 1 + cayley R y = ((2 * R : ℝ) : ℂ) / linePoint R (-y) := by
    rw [cayley, one_add_div (real_axis_ne hR _)]
    congr 1
    simp only [linePoint, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, axis_neg_sq hR]
  have hw := (lineWeight_pos R y).ne'
  field_simp
  ring

theorem cayley_chord {R : ℝ} (hR : R ≠ 0) (y z : ℝ) :
    (y-z)^2 = (R/2)^2 * ‖cayley R y - cayley R z‖ ^ 2 *
      (lineWeight R y * lineWeight R z) := by
  have he : cayley R y - cayley R z =
      (((2 * R * (y-z) : ℝ) : ℂ) * Complex.I) / (linePoint R (-y) * linePoint R (-z)) := by
    rw [cayley, cayley, div_sub_div _ _ (real_axis_ne hR _) (real_axis_ne hR _)]
    congr 1
    simp only [linePoint, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub]
    ring
  rw [he, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    div_pow |2 * R * (y-z)|, sq_abs, norm_mul, mul_pow ‖linePoint R (-y)‖, axis_neg_sq hR, axis_neg_sq hR]
  have hy := (lineWeight_pos R y).ne'
  have hz := (lineWeight_pos R z).ne'
  field_simp

end Erdos699.Peaks.Eight.FourPoint
