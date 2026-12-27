module

public import Erdos699.EightFourRealMinor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# A pointwise bound for the two alternants

Every variable occurs in exactly k − 1 pair factors and once more in the
bound for the two missing columns. The resulting exponent is exactly k.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset
variable {K : Type*} [NormedField K] {k : ℕ}

set_option maxHeartbeats 1400000

private theorem triangle_degree (w : Fin k → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, w i * w j) * (∏ i, w i) = ∏ i, w i ^ k := by
  have hswap : (∏ i : Fin k, ∏ j ∈ Ioi i, w j) =
      ∏ j : Fin k, ∏ _i ∈ Iio j, w j := prod_comm' (fun _ _ => by simp)
  simp only [prod_mul_distrib]
  rw [hswap, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [prod_const, prod_const, Fin.card_Ioi, Fin.card_Iio, ← pow_add, ← pow_succ]
  congr 1
  omega

private theorem pairwise_bound (x : Fin k → K) (w : Fin k → ℝ) (b : Fin k → Fin k → ℝ)
    (hg : ∀ i j, i < j → ‖x j - x i‖ ^ 2 ≤ b i j * (w i * w j)) :
    ‖(vandermonde x).det‖ ^ 2 ≤
      (∏ i, ∏ j ∈ Ioi i, b i j) * (∏ i, ∏ j ∈ Ioi i, w i * w j) := by
  rw [det_vandermonde, ← prod_mul_distrib]
  simp only [norm_prod, ← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => sq_nonneg _)) (fun i _ => ?_)
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j hj => hg i j (mem_Ioi.mp hj))

/-- Pointwise bound before integration. The factors b can retain the exact
squared heights on a common line, with constant gaps on different lines. -/
theorem norm_alternants_le (x : Fin k → K) (e : Fin k ↪ Fin (k+2))
    (w : Fin k → ℝ) (b : Fin k → Fin k → ℝ) (A : ℝ)
    (hx : ∀ i, (1 + ‖x i‖) ^ 2 ≤ A * w i)
    (hg : ∀ i j, i < j → ‖x j - x i‖ ^ 2 ≤ b i j * (w i * w j)) :
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det‖ ≤
      2 * A ^ k * (∏ i, w i ^ k) * (∏ i, ∏ j ∈ Ioi i, b i j) := by
  let P := ∏ i, (1 + ‖x i‖) ^ 2
  have hP : P ≤ A ^ k * ∏ i, w i := by
    have h := prod_le_prod₀ (s := univ) (fun i _ => sq_nonneg (1 + ‖x i‖))
      (fun i _ => hx i)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using h
  have hV := pairwise_bound x w b hg
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_minor_vandermonde x e) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← sq]
  have hp : 0 ≤ 2 * P := mul_nonneg zero_le_two (prod_nonneg (fun _ _ => sq_nonneg _))
  refine (mul_le_mul hV (mul_le_mul_of_nonneg_left hP zero_le_two) hp
    ((sq_nonneg _).trans hV)).trans_eq ?_
  rw [← triangle_degree]
  ac_rfl

end Erdos699.Peaks.Eight.FourPoint
