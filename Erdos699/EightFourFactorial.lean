module

public import Erdos699.EightFourJ
public import Erdos699.SevenStirling
import all Erdos699.SevenStirling
import all Erdos699.SevenLogFactorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on sums of logarithms of consecutive factorials

The half-logarithm term of Stirling's formula matches the first
difference of V. This gives a constant error per factorial, including
the endpoint 0!, without any dependence on the scale.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Real Finset Erdos699.Seven.Analytic
set_option maxHeartbeats 2200000

private theorem V_step {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x + log x / 2 - 1/4 ≤ V (x+1) - V x ∧
    V (x+1) - V x ≤ x * log x - x + log x / 2 + 3/4 := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have h' : 0 < x+1 := by positivity
  have hu := log_le_sub_one_of_pos (div_pos h' h)
  have hl := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h'.ne' h.ne'] at hu
  rw [log_div h.ne' h'.ne'] at hl
  have a := mul_le_mul_of_nonneg_left ((le_div_iff₀ h').mp (le_sub_iff_add_le.mp hl)) h'.le
  have b := mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mp (le_sub_iff_add_le.mp hu))
    (sq_nonneg (x+1))
  unfold V
  constructor
  · linarith only [a]
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [b,hx]

theorem factorial_step (j : ℕ) :
    1/6 ≤ log (j.factorial:ℝ) - (V ((j:ℝ)+1) - V j) ∧
    log (j.factorial:ℝ) - (V ((j:ℝ)+1) - V j) ≤ 5/4 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [V]
  have hs := integer_stirling j hj
  unfold mainTerm at hs
  have hi := V_step (show (1:ℝ) ≤ j by exact_mod_cast hj)
  exact ⟨by linarith only [hs.1,hi.2], by linarith only [hs.2,hi.1]⟩

def factorialSum (a l : ℕ) : ℝ :=
  ∑ j ∈ range l, log ((a+j).factorial:ℝ)

theorem factorial_sum_bounds (a l : ℕ) :
    (l:ℝ)/6 ≤ factorialSum a l - (V ((a:ℝ)+l) - V a) ∧
    factorialSum a l - (V ((a:ℝ)+l) - V a) ≤ 5*l/4 := by
  induction l with
  | zero => simp [factorialSum]
  | succ l ih =>
    have hs := factorial_step (a+l)
    rw [Nat.cast_add] at hs
    have he : factorialSum a (l+1) = factorialSum a l + log ((a+l).factorial:ℝ) :=
      sum_range_succ _ _
    rw [he, Nat.cast_succ, ← add_assoc (a:ℝ)]
    exact ⟨by linarith only [hs.1,ih.1], by linarith only [hs.2,ih.2]⟩

theorem V_scale {S : ℝ} (hS : 0 < S) (x : ℝ) :
    V (S*x) = S^2 * V x + (S*x)^2/2 * log S := by
  by_cases hx : x = 0
  · simp [V,hx]
  unfold V
  rw [log_mul hS.ne' hx]
  ring

theorem J_scale {S : ℝ} (hS : 0 < S) (t R a : ℝ) :
    J (S*t) R (S*a) = S^2 * J t R a := by
  unfold J
  rw [show 2*(S*a)-S*t = S*(2*a-t) by ring,
    show 2*(S*a)-2*(S*t) = S*(2*a-2*t) by ring,
    show S*a-S*t = S*(a-t) by ring]
  simp only [V_scale hS]
  ring

end Erdos699.Peaks.Eight.FourPoint
