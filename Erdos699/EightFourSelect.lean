module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Perm

/-!
# Replacing a Hankel matrix by point evaluations

The symmetrized determinant is separately linear in its k matrix
arguments. If each linear functional can be bounded by evaluation at
one point, use this fact k times, without a multiple integral.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Select
open Matrix Equiv Finset
set_option maxHeartbeats 1800000
variable {k : ℕ} {ι : Type*}

abbrev Square (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

def mixed (F : Fin k → Square k) : ℂ :=
  ∑ σ : Perm (Fin k), (Perm.sign σ:ℂ) * (Matrix.of fun i j => F i (σ i) j).det

theorem diagonal (A : Square k) : mixed (fun _ => A) = (k.factorial:ℂ) * A.det := by
  unfold mixed
  have h (σ : Perm (Fin k)) : (Perm.sign σ:ℂ) * (Matrix.of fun i j => A (σ i) j).det = A.det := by
    change (Perm.sign σ:ℂ) * (A.submatrix σ id).det = A.det
    rw [det_permute,← mul_assoc,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,
      Units.val_one,Int.cast_one,one_mul]
  simp only [h,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

private def single (F : Fin k → Square k) (r : Fin k) (σ : Perm (Fin k)) :
    Square k →ₗ[ℂ] ℂ where
  toFun A := ((Matrix.of fun i j => F i (σ i) j).updateRow r (A (σ r))).det
  map_add' A B := by
    change ((_ : Square k).updateRow r (A (σ r) + B (σ r))).det = _
    rw [det_updateRow_add]
  map_smul' t A := by
    change ((_ : Square k).updateRow r (t • A (σ r))).det = _
    rw [det_updateRow_smul]
    rfl

private def slot (F : Fin k → Square k) (r : Fin k) : Square k →ₗ[ℂ] ℂ :=
  ∑ σ : Perm (Fin k), (Perm.sign σ:ℂ) • single F r σ

private theorem slot_apply (F : Fin k → Square k) (r : Fin k) (A : Square k) :
    slot F r A = mixed (Function.update F r A) := by
  unfold slot mixed
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul]
  congr 1
  change ((Matrix.of fun i j => F i (σ i) j).updateRow r (A (σ r))).det = _
  congr 1
  ext i j
  by_cases h : i = r
  · subst i; simp
  · simp [h]

theorem select [Nonempty ι] (A : Square k) (B : ι → Square k)
    (h : ∀ L : Square k →ₗ[ℂ] ℂ, ∃ j, ‖L A‖ ≤ ‖L (B j)‖) :
    ∃ f : Fin k → ι, ‖(k.factorial:ℂ) * A.det‖ ≤ ‖mixed (fun i => B (f i))‖ := by
  classical
  let stage (s : Finset (Fin k)) (f : Fin k → ι) (i : Fin k) := if i ∈ s then B (f i) else A
  have aux (s : Finset (Fin k)) :
      ∃ f : Fin k → ι, ‖(k.factorial:ℂ) * A.det‖ ≤ ‖mixed (stage s f)‖ := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => Classical.arbitrary ι,?_⟩
      simp [stage,diagonal]
    | @insert r s hr ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨j,hj⟩ := h (slot (stage s f) r)
      rw [slot_apply,slot_apply] at hj
      have e₁ : Function.update (stage s f) r A = stage s f := by
        funext i
        by_cases hi : i = r
        · subst i; simp [stage,hr]
        · simp [hi]
      have e₂ : Function.update (stage s f) r (B j) = stage (insert r s) (Function.update f r j) := by
        funext i
        by_cases hi : i = r
        · subst i; simp [stage]
        · simp [stage,hi]
      rw [e₁,e₂] at hj
      exact ⟨_,hf.trans hj⟩
  obtain ⟨f,hf⟩ := aux univ
  exact ⟨f,by simpa [stage] using hf⟩

def sample (e : Fin k ↪ Fin (k+2)) (x w : ℂ) : Square k :=
  Matrix.of fun i j => w * x ^ (i.val + (e j).val)

theorem mixed_sample (e : Fin k ↪ Fin (k+2)) (x w : Fin k → ℂ) :
    mixed (fun i => sample e (x i) (w i)) =
      (∏ i, w i) * ((vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det) := by
  let A : Square k := Matrix.of fun i j => x i ^ (e j).val
  have ht (σ : Perm (Fin k)) :
      (Matrix.of fun i j => sample e (x i) (w i) (σ i) j).det =
        (∏ i, w i) * (∏ i, x i ^ (σ i).val) * A.det := by
    rw [← prod_mul_distrib,← det_mul_column]
    simp [sample,A,pow_add,mul_assoc]
  unfold mixed
  rw [← det_transpose (vandermonde x),det_apply' (vandermonde x).transpose,
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [ht]
  simp only [transpose_apply,vandermonde_apply,A]
  ac_rfl

end Erdos699.Peaks.Eight.FourPoint.Select
