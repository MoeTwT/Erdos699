module

public import Erdos699.EightFourRealMatrix
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Gram entries of the coefficient matrix

Reverse one row and use the convolution of X^i (1+X)^d with the reversed
row polynomial. This proof includes the zero entries outside the band.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Polynomial Finset
variable {l : ℕ}

set_option maxHeartbeats 500000

private theorem row_coeff (d : ℕ) (i : Fin l) (u : Fin (d+l)) :
    circleRows d l i u = ((X : ℝ[X]) ^ i.val * (1+X)^d).coeff u.val := by
  rw [coeff_X_pow_mul', coeff_one_add_X_pow]
  rfl

private theorem reversed_coeff (d : ℕ) (i : Fin l) (u : Fin (d+l)) :
    circleRows d l i u =
      ((X : ℝ[X]) ^ (l-1-i.val) * (1+X)^d).coeff (d+l-1-u.val) := by
  simp only [circleRows, of_apply, coeff_X_pow_mul', coeff_one_add_X_pow]
  by_cases hi : i.val ≤ u.val
  · rw [ite_eq_left hi]
    by_cases h : u.val - i.val ≤ d
    · rw [ite_eq_left (by omega : l-1-i.val ≤ d+l-1-u.val),
        show d+l-1-u.val-(l-1-i.val) = d-(u.val-i.val) by omega, Nat.choose_symm h]
    rw [ite_eq_right (by omega : ¬l-1-i.val ≤ d+l-1-u.val),
      Nat.choose_eq_zero_of_lt (by omega : d < u.val-i.val), Nat.cast_zero]
  rw [ite_eq_right hi, ite_eq_left (by omega : l-1-i.val ≤ d+l-1-u.val),
    Nat.choose_eq_zero_of_lt (by omega : d < d+l-1-u.val-(l-1-i.val)), Nat.cast_zero]

theorem circle_gram_entry (d : ℕ) (i j : Fin l) :
    (circleRows d l * (circleRows d l).transpose) i j =
      if j.val ≤ d + i.val then ((d+d).choose (d+i.val-j.val) : ℝ) else 0 := by
  let G := (X : ℝ[X]) ^ j.val * (1+X)^d
  let F := (X : ℝ[X]) ^ (l-1-i.val) * (1+X)^d
  calc
    _ = ∑ u : Fin (d+l), G.coeff u.val * F.coeff (d+l-1-u.val) := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl (fun u _ => ?_)
      rw [transpose_apply, reversed_coeff d i, row_coeff d j, mul_comm]
    _ = (G*F).coeff (d+l-1) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        show (d+l-1).succ = d+l by have hi := i.isLt; omega, ← Fin.sum_univ_eq_sum_range]
    _ = _ := by
      have hp : G * F = X ^ (j.val+(l-1-i.val)) * (1+X) ^ (d+d) := by
        unfold G F
        rw [pow_add, pow_add]
        ac_rfl
      simp only [hp, coeff_X_pow_mul', coeff_one_add_X_pow,
        show (j.val+(l-1-i.val) ≤ d+l-1) = (j.val ≤ d+i.val) by exact propext (by omega),
        show d+l-1-(j.val+(l-1-i.val)) = d+i.val-j.val by omega]

end Erdos699.Peaks.Eight.FourPoint
