module

public import Erdos699.EightFourRealCircle
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Coefficient and evaluation matrices for the circle alternant

The i-th row contains the coefficients of X^i (1+X)^d. The columns
evaluate powers at the sampled points of the circle.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Polynomial Finset
variable {l : ℕ}

set_option maxHeartbeats 450000

def circleRows (d l : ℕ) : Matrix (Fin l) (Fin (d+l)) ℝ :=
  .of fun i j => if i.val ≤ j.val then (d.choose (j.val-i.val) : ℝ) else 0

def circleColumns (z : Fin l → ℂ) (d : ℕ) : Matrix (Fin (d+l)) (Fin l) ℂ :=
  .of fun j i => z i ^ j.val

theorem circleColumns_bound (z : Fin l → ℂ) (d : ℕ) (hz : ∀ i, ‖z i‖ = 1) :
    ∀ i j, ‖circleColumns z d i j‖ ≤ 1 := by
  intro i j
  simp [circleColumns, norm_pow, hz]

theorem circle_matrix (z : Fin l → ℂ) (d : ℕ) :
    (circleRows d l).map Complex.ofReal * circleColumns z d =
      Matrix.of fun i j => (1 + z j)^d * (vandermonde z).transpose i j := by
  ext i j
  let P := (X : ℂ[X]) ^ i.val * (1 + X) ^ d
  have hcoeff (u : Fin (d+l)) :
      (circleRows d l i u : ℂ) = P.coeff u.val := by
    simp only [P, coeff_X_pow_mul', coeff_one_add_X_pow, circleRows, of_apply]
    split <;> simp
  have hdeg : P.natDegree < d+l := by
    have hc : ((1 + X : ℂ[X]) ^ d).natDegree = d := by
      rw [add_comm, ← C_1, (monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow, hc]
    omega
  have he := eval_eq_sum_range' hdeg (z j)
  rw [← Fin.sum_univ_eq_sum_range] at he
  simp only [Matrix.mul_apply, Matrix.map_apply, hcoeff, circleColumns, of_apply,
    transpose_apply, vandermonde_apply]
  rw [← he]
  simp only [P, eval_mul, eval_pow, eval_add, eval_one, eval_X, mul_comm]

theorem circle_matrix_det (z : Fin l → ℂ) (d : ℕ) :
    ((circleRows d l).map Complex.ofReal * circleColumns z d).det =
      circleAlternant z d := by
  rw [circle_matrix, det_mul_row, det_transpose, mul_comm, circleAlternant]

end Erdos699.Peaks.Eight.FourPoint
