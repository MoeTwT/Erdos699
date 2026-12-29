module

public import Erdos699.EightFourFrob
public import Erdos699.EightFourMoment
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# A denominator for the interpolation over a prime field

Allowing a monic denominator of degree at most h frees the highest h
coefficients of the reduced interpolant. After Frobenius this transfers
p*h degrees from the numerator to the denominator.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourFrob
open Polynomial FourPoint
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {K : Type*} [Field K]

private theorem shorten (D P : K[X]) (h : ℕ) (hm : D.Monic) (hd : h < D.natDegree) :
    ∃ A : K[X], A ≠ 0 ∧ A.natDegree ≤ h ∧
      ((A * P) %ₘ D).natDegree ≤ D.natDegree - 1 - h := by
  classical
  let row (i : Fin (h+1)) (j : Fin h) :=
    (((X:K[X])^i.val * P) %ₘ D).coeff (D.natDegree-h+j.val)
  have hr : ¬LinearIndependent K row := by
    intro hi
    have hf := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hf
    omega
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hr
  let A := ofFn (h+1) u
  have hA : A ≠ 0 := by
    intro hz
    apply hi
    have he := ofFn_coeff_eq_val_of_lt u i.isLt
    rw [show ofFn (h+1) u = 0 from hz, coeff_zero] at he
    exact he.symm
  have hc : A.natDegree < h+1 := ofFn_natDegree_lt (by omega) u
  refine ⟨A,hA,Nat.le_of_lt_succ hc,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro N hN
  by_cases he : N < D.natDegree
  · let j : Fin h := ⟨N-(D.natDegree-h),by omega⟩
    have hj : D.natDegree-h+j.val = N := by dsimp [j]; omega
    have hz := congrFun hu j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row, hj] at hz
    have eq : A = ∑ i : Fin (h+1), u i • (X:K[X])^i.val := by
      rw [as_sum_range_C_mul_X_pow' _ hc, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show A.coeff i.val = u i from ofFn_coeff_eq_val_of_lt u i.isLt, smul_eq_C_mul]
    rw [eq, Finset.sum_mul, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
    rw [smul_mul_assoc, map_smul, smul_eq_C_mul, coeff_C_mul]
    rfl
  · have hn : D ≠ 1 := by
      rintro rfl
      simp at hd
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt (A*P) hm hn).trans_le
      (le_of_not_gt he))

theorem rational_interpolant (t c : Fin 4 → K) (e : Fin 4 → ℕ)
    (ht : Function.Injective t) (h : ℕ) (hh : h < ∑ i, e i) :
    ∃ A V : K[X], A.Monic ∧ A.natDegree ≤ h ∧
      V.natDegree ≤ (∑ i,e i)-1-h ∧
      ∀ i, (X - C (t i)) ^ e i ∣ V - A * C (c i) := by
  obtain ⟨P,_,hp⟩ := reduced_interpolant t c e ht
  let D := denominator t e
  have hD : D.natDegree = ∑ i, e i := degree_denominator t e
  obtain ⟨A,ha,hd,hv⟩ := shorten D P h (monic_denominator t e) (hD.symm ▸ hh)
  rw [hD] at hv
  let z := C A.leadingCoeff⁻¹
  refine ⟨A*z,((A*P) %ₘ D)*z,monic_mul_leadingCoeff_inv ha,
    (natDegree_mul_C_le _ _).trans hd,(natDegree_mul_C_le _ _).trans hv,?_⟩
  intro i
  have hdiv : (X-C (t i))^e i ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (X-C (t j))^e j) (Finset.mem_univ i)
  rw [mul_right_comm A z, ← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [modByMonic_eq_sub_mul_div, sub_right_comm, ← mul_sub]
  exact dvd_sub (dvd_mul_of_dvd_right (hp i) A) (hdiv.mul_right _)

end Erdos699.Peaks.Eight.FourFrob
