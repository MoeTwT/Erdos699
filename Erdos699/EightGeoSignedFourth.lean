module

public import Erdos699.EightWideLineParallel
import Mathlib.Tactic.Ring

/-! # The fourth leading coefficient along a parallel family -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open MvPolynomial Line

set_option Elab.async false
set_option maxHeartbeats 1500000

private def axisLift (k : Fin 2) : Polynomial ℤ →+* Biv := Polynomial.eval₂RingHom C (X k)

private theorem restrict_axisLift (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ)
    (P : Polynomial ℤ) : restrict j a b (axisLift k P) = P := by
  have h : (restrict j a b).comp (axisLift k) = RingHom.id (Polynomial ℤ) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [axisLift,restrict]
    · simp [axisLift,restrict,Line.coords,hjk.symm]
  exact DFunLike.congr_fun h P

private theorem axisLift_degree (k : Fin 2) (P : Polynomial ℤ) :
    (axisLift k P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  simp only [map_mul,map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have hc : axisLift k (Polynomial.C (P.coeff i)) = C (P.coeff i) := by simp [axisLift]
  have hx : axisLift k (Polynomial.X : Polynomial ℤ) = X k := by simp [axisLift]
  rw [hc,hx,totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem axisDifference (j k : Fin 2) (hjk : j ≠ k) (a : ℤ)
    (F : Biv) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d) :
    ∃ G : Biv, G.totalDegree < d ∧ ∀ b : ℤ,
      restrict j a b F = restrict j a 0 F + Polynomial.C b * restrict j a b G := by
  have hz : restrict j a 0 (F - axisLift k (restrict j a 0 F)) = 0 := by
    rw [map_sub,restrict_axisLift j k hjk,sub_self]
  obtain ⟨G,hG⟩ := equation_dvd j k hjk a 0 hz
  refine ⟨G,?_,?_⟩
  · by_cases hg : G = 0
    · simpa [hg] using hd0
    have h := (totalDegree_sub F (axisLift k (restrict j a 0 F))).trans
      (max_le hd ((axisLift_degree _ _).trans ((degree_le _ _ _ _).trans hd)))
    have hdeg := equation_degree j k hjk a 0
    have hne : equation j k a 0 ≠ 0 := by
      intro e
      simp [e] at hdeg
    rw [hG,totalDegree_mul_of_isDomain hne hg,hdeg] at h
    omega
  · intro b
    have hline : restrict j a b (equation j k a 0) = Polynomial.C b := by
      simp only [equation,restrict,map_sub,map_mul,eval₂Hom_C,eval₂Hom_X',
        Line.coords,ite_true,ite_false,hjk.symm,map_zero,add_zero,add_sub_cancel_left]
    have he := congrArg (restrict j a b) hG
    rw [map_sub,restrict_axisLift j k hjk,map_mul,hline] at he
    exact sub_eq_iff_eq_add'.mp he

theorem fourth_coefficient (j k : Fin 2) (hjk : j ≠ k) (a : ℤ)
    (F : Biv) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 3 ≤ d) :
    ∃ A B C D : ℤ, ∀ b : ℤ, (restrict j a b F).coeff (d-3) = A + b*B + b^2*C + b^3*D := by
  obtain ⟨P,hp,he⟩ := axisDifference j k hjk a F d hd (by omega)
  obtain ⟨_,_,_,B,C,D,h⟩ := parallel_coefficients j k hjk a P (d-1) (by omega) (by omega)
  refine ⟨(restrict j a 0 F).coeff (d-3),B,C,D,?_⟩
  intro b
  have hb := (h b).2.2
  rw [show d-1-2 = d-3 by omega] at hb
  rw [he b,Polynomial.coeff_add,Polynomial.coeff_C_mul,hb]
  ring

end Erdos699.Peaks.Eight.Quint.Wide
