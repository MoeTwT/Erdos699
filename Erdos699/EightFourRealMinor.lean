module

public import Erdos699.EightFourRealCoeff
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# A uniform bound for the alternant with any two missing columns

Complete the selected alternant by putting unit rows at the two omitted
indices. A unitriangular change of basis replaces the last two powers by
the polynomials F and XF. The resulting block determinant factors through
the full Vandermonde determinant, including on the diagonals xᵢ = xⱼ.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial Matrix
variable {K : Type*} [NormedField K] {k : ℕ}

set_option maxHeartbeats 1400000

private theorem extend_columns (e : Fin k ↪ Fin (k+2)) :
    ∃ g : Fin k ⊕ Fin 2 ≃ Fin (k+2), ∀ i, g (.inl i) = e i := by
  classical
  have hcard : Fintype.card (Fin 2) = Fintype.card (↥((Set.range e)ᶜ : Set (Fin (k+2)))) := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    simp
  let f := Fintype.equivOfCardEq hcard
  exact ⟨(Equiv.sumCongr e.toEquivRange f).trans (Equiv.Set.sumCompl _), fun _ => rfl⟩

private theorem norm_det_columns {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι α K) (f g : ι ≃ α) :
    ‖(M.submatrix id f).det‖ = ‖(M.submatrix id g).det‖ := by
  let σ := f.trans g.symm
  have he : M.submatrix id f = (M.submatrix id g).submatrix id σ := by
    ext i j
    simp [σ]
  rw [he, det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

private def rowCompletion (x : Fin k → K) (r : Fin 2 → Fin (k+2)) :
    Matrix (Fin k ⊕ Fin 2) (Fin (k+2)) K :=
  .of fun i l => Sum.elim (fun a => x a ^ l.val) (fun a => if r a = l then 1 else 0) i

private def columnChange (x : Fin k → K) :
    Matrix (Fin (k+2)) (Fin k ⊕ Fin 2) K :=
  .of fun l j => Sum.elim (fun b => if l = Fin.castAdd 2 b then 1 else 0)
    (fun b => (missingPoly x b).coeff l.val) j

private def shortBlock (x : Fin k → K) (r : Fin 2 → Fin (k+2)) : Matrix (Fin 2) (Fin 2) K :=
  .of fun i j => (missingPoly x j).coeff (r i).val

private theorem det_completion (x : Fin k → K) (e : Fin k ↪ Fin (k+2))
    (g : Fin k ⊕ Fin 2 ≃ Fin (k+2)) (hg : ∀ i, g (.inl i) = e i) :
    ((rowCompletion x (fun i => g (.inr i))).submatrix id g).det =
      (Matrix.of fun i j => x i ^ (e j).val).det := by
  let B : Matrix (Fin k) (Fin 2) K := .of fun i j => x i ^ (g (.inr j)).val
  have he : (rowCompletion x (fun i => g (.inr i))).submatrix id g =
      fromBlocks (Matrix.of fun i j => x i ^ (e j).val) B 0 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [rowCompletion, hg]
    · rfl
    · simp [rowCompletion]
    · simp [rowCompletion, Matrix.one_apply]
  rw [he, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem det_change (x : Fin k → K) :
    ((columnChange x).submatrix finSumFinEquiv id).det = 1 := by
  let B : Matrix (Fin k) (Fin 2) K := .of fun i j => (missingPoly x j).coeff i.val
  let D := shortBlock x (Fin.natAdd k)
  have he : (columnChange x).submatrix finSumFinEquiv id = fromBlocks 1 B 0 D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [columnChange, Matrix.one_apply]
    · rfl
    · have hn : Fin.natAdd k i ≠ Fin.castAdd 2 j := by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
        omega
      simp [columnChange, hn]
    · rfl
  have hd (i : Fin 2) : D i i = 1 := by
    change (missingPoly x i).coeff (k + i.val) = 1
    rw [← missingPoly_degree x i]
    exact missingPoly_monic x i
  have hz : D 1 0 = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [missingPoly_degree]
    change k + 0 < k + 1
    omega
  rw [he, det_fromBlocks_zero₂₁, det_one, one_mul, det_fin_two, hd, hd, hz, mul_zero,
    sub_zero, one_mul]

private theorem det_changed (x : Fin k → K) (r : Fin 2 → Fin (k+2)) :
    (rowCompletion x r * columnChange x).det = (vandermonde x).det * (shortBlock x r).det := by
  let B : Matrix (Fin 2) (Fin k) K := .of fun i j => if r i = Fin.castAdd 2 j then 1 else 0
  have he : rowCompletion x r * columnChange x =
      fromBlocks (vandermonde x) 0 B (shortBlock x r) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [Matrix.mul_apply, rowCompletion, columnChange, vandermonde_apply]
    · have hdeg : (missingPoly x j).natDegree < k+2 := by
        rw [missingPoly_degree]
        omega
      have hz := missingPoly_eval x j i
      rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range] at hz
      simpa only [Matrix.mul_apply, rowCompletion, columnChange, of_apply, Sum.elim_inl,
        Sum.elim_inr, fromBlocks_apply₁₂, Matrix.zero_apply, mul_comm] using hz
    · simp [Matrix.mul_apply, rowCompletion, columnChange, B]
    · simp [Matrix.mul_apply, rowCompletion, columnChange, shortBlock]
  rw [he, det_fromBlocks_zero₁₂]

private theorem short_bound (x : Fin k → K) (r : Fin 2 → Fin (k+2)) :
    ‖(shortBlock x r).det‖ ≤ 2 * ∏ i, (1 + ‖x i‖)^2 := by
  have hm (a b c d : Fin 2) :
      ‖shortBlock x r a b * shortBlock x r c d‖ ≤ ∏ i, (1 + ‖x i‖)^2 := by
    rw [norm_mul, Finset.prod_pow, sq]
    exact mul_le_mul (missingPoly_bound x b (r a).val) (missingPoly_bound x d (r c).val)
      (norm_nonneg _) ((norm_nonneg _).trans (missingPoly_bound x b (r a).val))
  rw [det_fin_two, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hm _ _ _ _) (hm _ _ _ _))

/-- Uniform alternant bound for every choice of k columns among 0, …, k+1. -/
theorem norm_minor_vandermonde (x : Fin k → K) (e : Fin k ↪ Fin (k+2)) :
    ‖(Matrix.of fun i j => x i ^ (e j).val).det‖ ≤
      ‖(vandermonde x).det‖ * (2 * ∏ i, (1 + ‖x i‖)^2) := by
  obtain ⟨g,hg⟩ := extend_columns e
  let r := fun i : Fin 2 => g (.inr i)
  have he : ((rowCompletion x r).submatrix id finSumFinEquiv).det =
      (vandermonde x).det * (shortBlock x r).det := by
    rw [← det_changed, ← Matrix.submatrix_id_id (rowCompletion x r * columnChange x),
      ← Matrix.submatrix_mul_equiv _ _ id finSumFinEquiv id, det_mul, det_change, mul_one]
  rw [← det_completion x e g hg, norm_det_columns _ g finSumFinEquiv, he, norm_mul]
  exact mul_le_mul_of_nonneg_left (short_bound x r) (norm_nonneg _)

end Erdos699.Peaks.Eight.FourPoint
