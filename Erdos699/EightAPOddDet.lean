module

public import Erdos699.EightAPOddRoot
import all Erdos699.SevenFourDet
import Mathlib.Tactic.LinearCombination

/-!
# Adjacent forms for odd seeds

The determinant identity from column seven holds for arbitrary rational
parameters. The negative half-integral parameter is nonintegral, so the
same leading coefficient argument applies away from zero.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Polynomial Erdos699.Seven.Four

private theorem det_nonzero {y t : ℚ} (ht : 0 < t) (hy : y^2 = 1+4*t) {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+1+D) :
    (F (half A) (-half D) (m+1)).eval t * (F (-half D) (half A) (k+1)).eval t -
      y^2 * (F (half A) (-half D) m).eval t * (F (-half D) (half A) k).eval t ≠ 0 := by
  have hz : (det (half A) (-half D) m k).eval (-1/4) ≠ 0 := by
    rw [det, eval_sub,eval_mul,eval_mul,eval_mul,F_root,F_root,
      show line.eval (-1/4) = 0 by norm_num [line],zero_mul,zero_mul,sub_zero]
    exact mul_ne_zero (neg_ne hD _) (half_ne _ _)
  have hd := det_degree (half A) (-half D) m k
  have ha : half A + -half D = ((m+k+1 : ℕ):ℚ) := by
    unfold half
    rw [he]
    push_cast
    ring
  suffices (det (half A) (-half D) m k).eval t ≠ 0 by
    rwa [det,eval_sub,eval_mul,eval_mul,eval_mul,
      show line.eval t = y^2 by simp only [line,eval_add,eval_one,eval_mul,eval_C,eval_X,hy]] at this
  obtain ⟨q,hq⟩ := det_order ha
  rw [hq] at hz hd ⊢
  have hn : q ≠ 0 := by intro hf; simp [hf] at hz
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have hc := eq_C_of_natDegree_le_zero (by omega : q.natDegree ≤ 0)
  rw [eval_mul,eval_pow,eval_X,hc,eval_C] at hz ⊢
  exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hz)


theorem nonzero_odd {y t : ℚ} (ht : 0 < t) (hy : y^2 = 1+4*t)
    {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+1+D) {c d : ℤ} (hd : d ≠ 0) :
    (d:ℚ) * (y^(2*(A-(k+1))+1) * (F (-half D) (half A) (k+1)).eval t) -
      c * (F (half A) (-half D) m).eval t ≠ 0 ∨
    (d:ℚ) * (y^(2*(A-k)+1) * (F (-half D) (half A) k).eval t) -
      c * (F (half A) (-half D) (m+1)).eval t ≠ 0 := by
  by_contra! h
  have h₁ := sub_eq_zero.mp h.1
  have h₂ := sub_eq_zero.mp h.2
  rw [show 2*(A-k)+1 = 2*(A-(k+1))+1+2 by omega,pow_add] at h₂
  apply det_nonzero ht hy hD he
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hy0 : y ≠ 0 := by intro e; rw [e] at hy; linarith
  apply mul_left_cancel₀ (show (d:ℚ)*y^(2*(A-(k+1))+1) ≠ 0 from mul_ne_zero hdq (pow_ne_zero _ hy0))
  linear_combination (F (half A) (-half D) (m+1)).eval t * h₁ -
    (F (half A) (-half D) m).eval t * h₂

end Erdos699.Peaks.Eight.AP
