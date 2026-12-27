module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Perm

/-!
# Finite sums of products of determinants

Sum over ordered samples with replacement. This keeps the identity
valid for every pair of dimensions without choosing an ordering of
subsets. Sign cancellation gives the factorial exactly.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset Equiv
variable {R : Type*} [CommRing R] {l d : ℕ}
set_option maxHeartbeats 2000000

theorem det_product_sum (A : Matrix (Fin l) (Fin d) R) (B : Matrix (Fin d) (Fin l) R) :
    (A*B).det = ∑ f : Fin l → Fin d, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  simp only [submatrix_apply, id_eq, prod_mul_distrib, sum_mul, mul_assoc]

theorem det_samples (A B : Matrix (Fin l) (Fin d) R) :
    (∑ f : Fin l → Fin d, (A.submatrix id f).det * (B.submatrix id f).det) =
      (l.factorial:R) * (A*B.transpose).det := by
  calc
    _ = ∑ σ : Perm (Fin l), (Perm.sign σ:R) *
        (A * (B.submatrix σ id).transpose).det := by
      simp only [det_product_sum, transpose_apply, submatrix_apply, id_eq, mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro f _
      conv_lhs => rhs; rw [det_apply']
      simp only [mul_sum,submatrix_apply]
      apply sum_congr rfl
      intro σ _
      ac_rfl
    _ = ∑ _ : Perm (Fin l), (A * B.transpose).det := by
      apply sum_congr rfl
      intro σ _
      have he : A * (B.submatrix σ id).transpose = (A * B.transpose).submatrix id σ := by
        ext i j
        simp [Matrix.mul_apply]
      rw [he,det_permute',← mul_assoc,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one,one_mul]
    _ = _ := by simp [Fintype.card_perm]

theorem sample_bound (A : Matrix (Fin l) (Fin d) ℝ) (B : Matrix (Fin d) (Fin l) ℂ)
    (hb : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖(A.map Complex.ofReal * B).det‖ ^ 2 ≤
      (d:ℝ)^l * ((l.factorial:ℝ) * (A*A.transpose).det) := by
  let g (f : Fin l → Fin d) := |(A.submatrix id f).det|
  have h : ‖(A.map Complex.ofReal * B).det‖ ≤ ∑ f, g f := by
    rw [det_product_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    have hp : ‖∏ i, B (f i) i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb _ _)
    have he : ((A.map Complex.ofReal).submatrix id f).det = ((A.submatrix id f).det : ℂ) :=
      (Complex.ofRealHom.map_det_submatrix _ _ _).symm
    rw [norm_mul,he,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hp
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := g)
  simp only [g,sq_abs,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at ht
  rw [← det_samples]
  simpa only [sq] using ht

end Erdos699.Peaks.Eight.FourPoint
