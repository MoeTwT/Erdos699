module

public import Erdos699.EightFourSelect
public import Erdos699.EightFourMoment
import Mathlib.Data.Matrix.Basis

/-!
# A one-variable criterion for a pointwise bound on Hankel minors

The testing polynomials have degree at most 2k. Each of the k selected
points may be on a different vertical line and at a different height.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Select
open Matrix Polynomial
set_option maxHeartbeats 1800000
variable {k : ℕ} {ι : Type*}

private theorem entries (L : Square k →ₗ[ℂ] ℂ) (A : Square k) :
    L A = ∑ i, ∑ j, (L (Matrix.single i j 1)) * A i j := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

def tester (L : Square k →ₗ[ℂ] ℂ) (e : Fin k ↪ Fin (k+2)) : ℂ[X] :=
  ∑ i : Fin k, ∑ j : Fin k, L (Matrix.single i j 1) • (X:ℂ[X]) ^ (i.val + (e j).val)

theorem tester_degree (L : Square k →ₗ[ℂ] ℂ) (e : Fin k ↪ Fin (k+2)) :
    (tester L e).natDegree ≤ 2*k := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [smul_eq_C_mul]
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)

private def momentMap (D P : ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun Q := ((Q*P) %ₘ D).coeff (D.natDegree-1)
  map_add' Q R := by
    rw [add_mul, ← modByMonicHom_apply, map_add, coeff_add]
    rfl
  map_smul' a Q := by
    rw [smul_mul_assoc, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply]
    rfl

theorem hankel_bound [Nonempty ι] (D P : ℂ[X]) (e : Fin k ↪ Fin (k+2)) (x w : ι → ℂ)
    (h : ∀ Q : ℂ[X], Q.natDegree ≤ 2*k → ∃ j,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤ ‖w j * Q.eval (x j)‖) :
    ∃ f : Fin k → ι, ‖(k.factorial:ℂ) * ((hankel D P k).submatrix id e).det‖ ≤
      ‖(∏ i, w (f i)) * ((vandermonde (fun i => x (f i))).det *
        (Matrix.of fun i j => x (f i) ^ (e j).val).det)‖ := by
  let A : Square k := (hankel D P k).submatrix id e
  have hd (L : Square k →ₗ[ℂ] ℂ) : ∃ j, ‖L A‖ ≤ ‖L (sample e (x j) (w j))‖ := by
    obtain ⟨j,hj⟩ := h (tester L e) (tester_degree L e)
    have h₁ : L A = momentMap D P (tester L e) := by
      rw [entries]
      simp only [tester,map_sum,map_smul,smul_eq_mul]
      rfl
    have h₂ : L (sample e (x j) (w j)) = w j * (tester L e).eval (x j) := by
      rw [entries]
      simp only [tester,eval_finsetSum,eval_smul,eval_pow,eval_X,Finset.mul_sum,
        smul_eq_mul,sample,of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ac_rfl
    exact ⟨j,by rw [h₁,h₂]; exact hj⟩
  obtain ⟨f,hf⟩ := select A (fun j => sample e (x j) (w j)) hd
  refine ⟨f,?_⟩
  rw [← mixed_sample e (fun i => x (f i)) (fun i => w (f i))]
  exact hf

end Erdos699.Peaks.Eight.FourPoint.Select
