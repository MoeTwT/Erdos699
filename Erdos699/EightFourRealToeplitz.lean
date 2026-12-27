module

public import Erdos699.EightFourRealGram
public import Erdos699.EightFourToeplitzProduct
public import Erdos699.EightFourSampling
import Mathlib.Tactic.NormNum

/-!
# A single-line bound by binomial Toeplitz determinants

Cauchy–Schwarz on ordered samples costs (d+l)^l. The resulting Gram
determinant has the exact factorial product. The pointwise majorant
retains one inverse quadratic weight at every integration variable.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset
variable {l : ℕ}

set_option maxHeartbeats 500000

theorem circleRows_entry (d : ℕ) (i : Fin l) (j : Fin (d+l)) :
    circleRows d l i j = Toeplitz.entry ℝ d j.val i.val := rfl

theorem circle_gram (d l : ℕ) :
    circleRows d l * (circleRows d l).transpose = Toeplitz.binomial ℝ (d+d) d l := by
  ext i j
  exact circle_gram_entry d i j

/-- Cauchy–Schwarz bound for the weighted Vandermonde on the unit circle. -/
theorem circle_norm_bound (z : Fin l → ℂ) (d : ℕ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖circleAlternant z d‖ ^ 2 ≤
      ((d+l : ℕ) : ℝ)^l * ((l.factorial : ℝ) * ∏ j : Fin l, Toeplitz.term ℝ d d j.val) := by
  have h := sample_bound (circleRows d l) (circleColumns z d) (circleColumns_bound z d hz)
  rw [circle_matrix_det, circle_gram, Toeplitz.product] at h
  exact h

def lineSampleConstant (R : ℝ) (l d : ℕ) : ℝ :=
  (R/2) ^ (l*l) / 4 ^ (l*d) *
    (((d+l : ℕ) : ℝ)^l * ((l.factorial : ℝ) * ∏ j : Fin l, Toeplitz.term ℝ d d j.val))

/-- Pointwise bound with the Jacobian included, for weight exponent l+d. -/
theorem line_sample_bound {R : ℝ} (hR : 0 < R) (y : Fin l → ℝ) (d : ℕ) :
    ((vandermonde y).det ^ 2 * (∏ i, (R/2) * lineWeight R (y i))) /
        (∏ i, lineWeight R (y i) ^ (l+d)) ≤ lineSampleConstant R l d := by
  rw [cayley_with_jacobian hR.ne']
  exact mul_le_mul_of_nonneg_left (circle_norm_bound _ d (fun i => norm_cayley hR.ne' (y i)))
    (div_nonneg (pow_nonneg (div_nonneg hR.le zero_le_two) _) (pow_nonneg (by norm_num) _))

/-- Integrable majorant in the original real coordinates. -/
theorem line_sample_decay {R : ℝ} (hR : 0 < R) (y : Fin l → ℝ) (d : ℕ) :
    (vandermonde y).det ^ 2 / (∏ i, lineWeight R (y i) ^ (l+d)) ≤
      lineSampleConstant R l d * ∏ i, ((R/2) * lineWeight R (y i))⁻¹ := by
  have h := line_sample_bound hR y d
  rw [mul_div_right_comm] at h
  rw [prod_inv_distrib, ← div_eq_mul_inv]
  exact (le_div_iff₀ (prod_pos (fun i _ => mul_pos (half_pos hR)
    (lineWeight_pos R (y i))))).mpr h

end Erdos699.Peaks.Eight.FourPoint
