module

public import Erdos699.EightFourFactorial
public import Erdos699.EightFourToeplitzProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A two-sided logarithmic estimate for the Toeplitz product

There are two positive and two negative factorial terms per index.
The common part of their errors cancels, leaving at most 13/6 per index.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Toeplitz
open Real Finset
set_option maxHeartbeats 2000000

private theorem positive (j : ℕ) : 0 < (j.factorial:ℝ) := by
  exact_mod_cast Nat.factorial_pos j

theorem term_pos (m n j : ℕ) : 0 < term ℝ m n j :=
  div_pos (mul_pos (positive _) (positive _)) (mul_pos (positive _) (positive _))

theorem product_pos (m n l : ℕ) : 0 < ∏ j : Fin l, term ℝ m n j.val :=
  prod_pos (fun j _ => term_pos m n j.val)

theorem log_terms (m n l : ℕ) :
    log (∏ j : Fin l, term ℝ m n j.val) =
      factorialSum 0 l + factorialSum (m+n) l - factorialSum m l - factorialSum n l := by
  rw [log_prod (fun j _ => (term_pos m n j.val).ne'), Fin.sum_univ_eq_sum_range (fun j => log (term ℝ m n j)) l]
  unfold factorialSum
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [term, log_div (mul_pos (positive _) (positive _)).ne' (mul_pos (positive _) (positive _)).ne',
    log_mul (positive _).ne' (positive _).ne', log_mul (positive _).ne' (positive _).ne', Nat.zero_add]
  ring

def contribution (d l : ℕ) : ℝ :=
  V l + V ((d:ℝ)+d+l) - V ((d:ℝ)+d) - 2*V ((d:ℝ)+l) + 2*V d

theorem log_terms_bounds (d l : ℕ) :
    |log (∏ j : Fin l, term ℝ d d j.val) - contribution d l| ≤ (13/6)*(l:ℝ) := by
  have h₀ := factorial_sum_bounds 0 l
  have h₁ := factorial_sum_bounds d l
  have h₂ := factorial_sum_bounds (d+d) l
  rw [Nat.cast_zero, zero_add, show V 0 = 0 by simp [V], sub_zero] at h₀
  rw [Nat.cast_add] at h₂
  rw [abs_le, log_terms, contribution]
  constructor
  · linarith only [h₀.1,h₂.1,h₁.2]
  · linarith only [h₀.2,h₂.2,h₁.1]

theorem log_det_bounds (d l : ℕ) :
    |log (binomial ℝ (d+d) d l).det - contribution d l| ≤ (13/6)*(l:ℝ) := by
  rw [product]
  exact log_terms_bounds d l

theorem log_with_scale {R : ℝ} (hr : 0 < R) (l d : ℕ) :
    log ((R/2)^(l*l) / 4^(l*d)) + contribution d l = J l R ((d:ℝ)+l) := by
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_div hr.ne' (by norm_num), h4]
  unfold contribution J
  rw [show 2*((d:ℝ)+l)-l = (d:ℝ)+d+l by ring,
      show 2*((d:ℝ)+l)-2*l = (d:ℝ)+d by ring, add_sub_cancel_right]
  push_cast
  ring

end Erdos699.Peaks.Eight.FourPoint.Toeplitz
