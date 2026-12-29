module

public import Erdos699.EightFiveRoots
public import Erdos699.EightQuintIndices
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Elementary sums on four sections of a quintic

Symmetric fourth and third differences in Y extract the coefficient
of Y⁴ and a combination of those of Y³ and Y⁵. As functions of X these
have degrees at most one and two. The Y⁵ term cancels in the final sum.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 3000000

private def fourth (f : ℤ → ℤ) : ℤ := f 2 - 4*f 1 + 6*f 0 - 4*f (-1) + f (-2)
private def third (f : ℤ → ℤ) : ℤ := f 2 - f (-2) - 2*(f 1 - f (-1))

private theorem fourth_split (R : Roots) :
    fourth R.val = -24*(R.total : ℤ) := by
  simp only [fourth,Roots.val,Roots.total,Nat.cast_add]
  ring

private theorem third_split (R : Roots) :
    third R.val = 12*(R.pair : ℤ) + 60 := by
  simp only [third,Roots.val,Roots.pair,Nat.cast_add,Nat.cast_mul]
  ring

/-- Evaluation as a sum of two-variable monomials. -/
theorem eval_xy_sum (F : Biv) (x y : ℤ) :
    eval ![x,y] F = ∑ d ∈ F.support, F.coeff d * x^(d 0) * y^(d 1) := by
  conv_lhs => rw [as_sum F, map_sum]
  apply sum_congr rfl
  intro d _
  rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X]
  rfl

private theorem fourth_sum (F : Biv) (x : ℤ) :
    fourth (fun y => eval ![x,y] F) =
      ∑ d ∈ F.support, F.coeff d * x^(d 0) * fourth (fun y => y^(d 1)) := by
  simp only [fourth,eval_xy_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem third_sum (F : Biv) (x : ℤ) :
    third (fun y => eval ![x,y] F) =
      ∑ d ∈ F.support, F.coeff d * x^(d 0) * third (fun y => y^(d 1)) := by
  simp only [third,eval_xy_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem affine {F : Biv} (hF : F.totalDegree ≤ 5) (x : ℤ) :
    fourth (fun y => eval ![x,y] F) + (x-4)*fourth (fun y => eval ![3,y] F) =
      (x-3)*fourth (fun y => eval ![4,y] F) := by
  simp only [fourth_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have h := mem_indices.mp (support_le hF hd)
  by_cases he : d 1 ≤ 3
  · have hz : fourth (fun y => y^(d 1)) = 0 := by
      rcases (show d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 ∨ d 1 = 3 by omega) with h|h|h|h <;>
        rw [h] <;> decide
    simp only [hz,mul_zero,add_zero]
  rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with h|h <;> rw [h] <;> ring

private theorem quadratic {F : Biv} (hF : F.totalDegree ≤ 5) :
    third (fun y => eval ![7,y] F) + 2*third (fun y => eval ![4,y] F) =
      third (fun y => eval ![3,y] F) + 2*third (fun y => eval ![6,y] F) := by
  simp only [third_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have h := mem_indices.mp (support_le hF hd)
  by_cases he : d 1 ≤ 2
  · have hz : third (fun y => y^(d 1)) = 0 := by
      rcases (show d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 by omega) with h|h|h <;>
        rw [h] <;> decide
    simp only [hz,mul_zero,add_zero]
  rcases (show d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 by omega) with h|h|h <;> rw [h] <;> ring

private theorem fourth_eval {F : Biv} {R : Roots} {K x : ℤ}
    (hs : ∀ y : ℤ, eval ![x,y] F = K * R.val y) :
    fourth (fun y => eval ![x,y] F) = (-24*K)*(R.total : ℤ) := by
  calc
    _ = K * fourth R.val := by simp only [fourth,hs]; ring
    _ = _ := by rw [fourth_split]; ring

private theorem third_eval {F : Biv} {R : Roots} {K x : ℤ}
    (hs : ∀ y : ℤ, eval ![x,y] F = K * R.val y) :
    third (fun y => eval ![x,y] F) = (12*K)*(R.pair : ℤ) + 60*K := by
  calc
    _ = K * third R.val := by simp only [third,hs]; ring
    _ = _ := by rw [third_split]; ring

theorem root_moments {F : Biv} {K : ℤ} {A B C D : Roots}
    (hF : F.totalDegree ≤ 5) (hk : K ≠ 0)
    (ha : ∀ y : ℤ, eval ![3,y] F = K * A.val y)
    (hb : ∀ y : ℤ, eval ![4,y] F = K * B.val y)
    (hc : ∀ y : ℤ, eval ![6,y] F = K * C.val y)
    (hd : ∀ y : ℤ, eval ![7,y] F = K * D.val y) :
    C.total+2*A.total = 3*B.total ∧ D.total+3*A.total = 4*B.total ∧
    D.pair+2*B.pair = A.pair+2*C.pair := by
  have h6 := affine hF 6
  have h7 := affine hF 7
  have hq := quadratic hF
  rw [fourth_eval ha,fourth_eval hb,fourth_eval hc] at h6
  rw [fourth_eval ha,fourth_eval hb,fourth_eval hd] at h7
  rw [third_eval ha,third_eval hb,third_eval hc,third_eval hd] at hq
  have hk4 : -24*K ≠ 0 := mul_ne_zero (by decide) hk
  have hk3 : 12*K ≠ 0 := mul_ne_zero (by decide) hk
  refine ⟨Int.ofNat_inj.mp (mul_left_cancel₀ hk4 ?_),
    Int.ofNat_inj.mp (mul_left_cancel₀ hk4 ?_),Int.ofNat_inj.mp (mul_left_cancel₀ hk3 ?_)⟩
  · simp only [Nat.cast_add,Nat.cast_mul]
    ring_nf at h6 ⊢
    exact h6
  · simp only [Nat.cast_add,Nat.cast_mul]
    ring_nf at h7 ⊢
    exact h7
  simp only [Nat.cast_add,Nat.cast_mul]
  apply add_right_cancel (b:=180*K)
  ring_nf at hq ⊢
  exact hq

end Erdos699.Peaks.Eight.Quint
