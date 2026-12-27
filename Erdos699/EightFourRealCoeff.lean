module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# The two auxiliary columns for a four-point Hankel minor

The columns of coefficients of F = ∏ᵢ (X − xᵢ) and XF annihilate the
rectangular Vandermonde matrix. All their entries share the same bound.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial

variable {K : Type*} [NormedField K] {k : ℕ}

theorem norm_coeff_linear_prod {ι : Type*} (x : ι → K) (s : Finset ι) (j d : ℕ) :
    ‖((∏ i ∈ s, (X - C (x i))) * X ^ j).coeff d‖ ≤ ∏ i ∈ s, (1 + ‖x i‖) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, one_mul, coeff_X_pow]
    split <;> simp
  | @insert i s hi ih =>
    let F := (∏ r ∈ s, (X - C (x r))) * X ^ j
    let b := ∏ r ∈ s, (1 + ‖x r‖)
    have hX : ‖(X * F).coeff d‖ ≤ b := by
      cases d with
      | zero =>
        rw [coeff_X_mul_zero, norm_zero]
        exact (norm_nonneg _).trans (ih 0)
      | succ d =>
        rw [coeff_X_mul]
        exact ih d
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, sub_mul, coeff_sub,
      coeff_C_mul, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add hX ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih d) (norm_nonneg _)

def missingPoly (x : Fin k → K) (j : Fin 2) : K[X] :=
  (∏ i, (X - C (x i))) * X ^ j.val

theorem missingPoly_monic (x : Fin k → K) (j : Fin 2) :
    (missingPoly x j).Monic :=
  (monic_prod_X_sub_C x Finset.univ).mul (monic_X_pow j.val)

theorem missingPoly_degree (x : Fin k → K) (j : Fin 2) :
    (missingPoly x j).natDegree = k + j.val := by
  unfold missingPoly
  rw [natDegree_mul (monic_prod_X_sub_C x Finset.univ).ne_zero (monic_X_pow _).ne_zero,
    natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i)), natDegree_X_pow]
  simp

theorem missingPoly_eval (x : Fin k → K) (j : Fin 2) (i : Fin k) :
    (missingPoly x j).eval (x i) = 0 := by
  rw [missingPoly, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  simp

theorem missingPoly_bound (x : Fin k → K) (j : Fin 2) (d : ℕ) :
    ‖(missingPoly x j).coeff d‖ ≤ ∏ i, (1 + ‖x i‖) :=
  norm_coeff_linear_prod x Finset.univ j.val d

end Erdos699.Peaks.Eight.FourPoint
