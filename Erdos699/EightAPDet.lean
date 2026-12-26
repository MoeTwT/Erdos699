module

public import Erdos699.EightAPForms
import all Erdos699.SevenFourDet
import Mathlib.Tactic.LinearCombination

/-!
# Adjacent forms for the even seed

The determinant identity from column seven holds for arbitrary rational
parameters. The negative half-integral parameter is nonintegral, so the
same leading coefficient argument applies at 63/4.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Polynomial Erdos699.Seven.Four

private theorem det_nonzero {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+1+D) :
    (F (half A) (-half D) (m+1)).eval (63/4) * (F (-half D) (half A) (k+1)).eval (63/4) -
      64 * (F (half A) (-half D) m).eval (63/4) * (F (-half D) (half A) k).eval (63/4) ≠ 0 := by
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
  suffices (det (half A) (-half D) m k).eval (63/4) ≠ 0 by
    rwa [det,eval_sub,eval_mul,eval_mul,eval_mul,
      show line.eval (63/4) = 64 by norm_num [line]] at this
  obtain ⟨q,hq⟩ := det_order ha
  rw [hq] at hz hd ⊢
  have hn : q ≠ 0 := by intro hf; simp [hf] at hz
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have hc := eq_C_of_natDegree_le_zero (by omega : q.natDegree ≤ 0)
  rw [eval_mul,eval_pow,eval_X,hc,eval_C] at hz ⊢
  exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hz)

private theorem vanish {A D m k E : ℕ} (hD : 1 ≤ D)
    (hs : 2*k+E = 2*m+3*(2*(A-k)+1)) {c d : ℤ}
    (h : d * (2^E * form (neg_int hD) (half_int A) k) - c * form (half_int A) (neg_int hD) m = 0) :
    (d:ℚ) * 8^(2*(A-k)+1) * (F (-half D) (half A) k).eval (63/4) =
      c * (F (half A) (-half D) m).eval (63/4) := by
  have ht : (d:ℚ) * ((2:ℚ)^E * form (neg_int hD) (half_int A) k) =
      c * (form (half_int A) (neg_int hD) m : ℚ) := by exact_mod_cast sub_eq_zero.mp h
  have hr : (4:ℚ)^k * 2^E = 4^m * 8^(2*(A-k)+1) := by exact_mod_cast scale_eq hs
  rw [form_eq,form_eq,← mul_assoc _ (4^k),mul_comm ((2:ℚ)^E) (4^k),hr] at ht
  apply mul_left_cancel₀ (show (4:ℚ)^m ≠ 0 by positivity)
  linear_combination ht

theorem nonzero {A D m k E : ℕ} (hD : 1 ≤ D) (he : A = m+k+1+D)
    (hs : 2*(k+1)+E = 2*m+3*(2*(A-(k+1))+1)) {c d : ℤ} (hd : d ≠ 0) :
    d * (2^E * form (neg_int hD) (half_int A) (k+1)) -
      c * form (half_int A) (neg_int hD) m ≠ 0 ∨
    d * (2^(E+10) * form (neg_int hD) (half_int A) k) -
      c * form (half_int A) (neg_int hD) (m+1) ≠ 0 := by
  by_contra! h
  have h₁ := vanish hD hs h.1
  have h₂ := vanish hD (by omega) h.2
  rw [show 2*(A-k)+1 = 2*(A-(k+1))+1+2 by omega,pow_add,
    show (8:ℚ)^2 = 64 by norm_num] at h₂
  apply det_nonzero hD he
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  apply mul_left_cancel₀ (show (d:ℚ)*8^(2*(A-(k+1))+1) ≠ 0 from mul_ne_zero hdq (by positivity))
  linear_combination (F (half A) (-half D) (m+1)).eval (63/4) * h₁ -
    (F (half A) (-half D) m).eval (63/4) * h₂

end Erdos699.Peaks.Eight.AP
