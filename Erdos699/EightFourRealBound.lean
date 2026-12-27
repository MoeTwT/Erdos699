module

public import Erdos699.EightFourRealDecay

/-!
# Pointwise estimate for the four-pole alternant integral

The denominator absorbs the full quadratic weight from the two alternants.
What remains on each vertical line is a Vandermonde square divided by
the product of the prescribed one-variable weights.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset

set_option maxHeartbeats 450000

/-- Uniform pointwise bound for the symmetrized determinant kernel. The
integer L i denotes the remaining decay exponent at the i-th variable. -/
theorem line_kernel_bound {k : ℕ} (e : Fin k ↪ Fin (k+2)) (q y r : Fin k → ℝ)
    (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin k → ℕ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, (1+q i)^2 + (r i)^2 ≤ 121)
    (hg : ∀ i j, q i ≠ q j → (r i)^2 + (r j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i a, r i ≤ |q i - t a|)
    (hL : ∀ i, 2 * ((L i + k : ℕ) : ℝ) ≤ ∑ a, (m a : ℝ) * (r i/(q i-t a))^2) :
    let x := fun i => linePoint (q i) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ a, (x i - (t a : ℂ)) ^ m a)‖ ≤
      (2 * 121 ^ k * (∏ i, ∏ j ∈ Ioi i,
        if q j = q i then (y j - y i)^2 else (q j - q i)^2)) /
      (∏ i, Real.exp (poleRate (q i) t m) * (1 + (y i / r i)^2) ^ L i) := by
  let w := fun i => 1 + (y i / r i)^2
  let F := fun i => Real.exp (poleRate (q i) t m) * w i ^ L i
  intro x
  let B := ∏ i, ∏ j ∈ Ioi i,
    if q j = q i then (y j - y i)^2 else (q j - q i)^2
  have hw (i) : 0 < w i := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hF (i) : 0 < F i := mul_pos (Real.exp_pos _) (pow_pos (hw i) _)
  have hW : 0 < ∏ i, w i ^ k := prod_pos (fun i _ => pow_pos (hw i) _)
  have hD : (∏ i, F i) * (∏ i, w i ^ k) ≤ ‖∏ i, ∏ a, (x i - (t a : ℂ)) ^ m a‖ := by
    rw [norm_prod, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => (mul_pos (hF i) (pow_pos (hw i) _)).le) (fun i _ => ?_)
    have h := line_denominator (q i) (y i) (r i) t m (L i + k) (hr i) (hd i) (hL i)
    rw [pow_add, ← mul_assoc] at h
    exact h
  have hN := norm_line_alternants e q y r hq (fun i => (hr i).ne') hb hg
  change ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det‖ ≤
    2 * 121 ^ k * (∏ i, w i ^ k) * B at hN
  rw [mul_right_comm (2 * 121 ^ k)] at hN
  rw [norm_div]
  refine (div_le_div₀ ((norm_nonneg _).trans hN) hN
    (mul_pos (prod_pos (fun i _ => hF i)) hW) hD).trans_eq ?_
  exact mul_div_mul_right _ _ hW.ne'

end Erdos699.Peaks.Eight.FourPoint
