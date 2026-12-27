module

public import Erdos699.EightFourRealKernel
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# The alternant kernel on vertical lines

On a common line the vertical difference survives exactly. Between distinct
lines the squared horizontal distance suffices after multiplying by a
quadratic weight at each endpoint.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset

set_option maxHeartbeats 250000

def linePoint (q y : ℝ) : ℂ := (q : ℂ) + (y : ℂ) * Complex.I

theorem line_distance (q t y z : ℝ) :
    ‖linePoint q y - linePoint t z‖ ^ 2 = (q-t)^2 + (y-z)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [linePoint, sq]

private theorem two_squares (a b c d : ℝ) :
    (a*c + b*d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  calc
    _ ≤ (a*c + b*d)^2 + (a*d - b*c)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by ring

theorem line_one_norm {q r : ℝ} (y : ℝ) (hq : 0 ≤ q) (hr : r ≠ 0)
    (hb : (1+q)^2 + r^2 ≤ 121) :
    (1 + ‖linePoint q y‖)^2 ≤ 121 * (1 + (y/r)^2) := by
  have hn : ‖linePoint q y‖ ≤ q + |y| := by
    unfold linePoint
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq] using norm_add_le (q : ℂ) ((y : ℂ) * Complex.I)
  have h := two_squares (1+q) r 1 (|y|/r)
  rw [mul_one, mul_div_cancel₀ _ hr, one_pow, div_pow, sq_abs, ← div_pow] at h
  calc
    _ ≤ (1 + q + |y|)^2 := by
      rw [add_assoc]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
        (add_le_add_right hn _) _
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hb (add_nonneg zero_le_one (sq_nonneg _)))

theorem line_cross {q t r s : ℝ} (y z : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hg : r^2 + s^2 ≤ (q-t)^2) :
    ‖linePoint q y - linePoint t z‖ ^ 2 ≤
      (q-t)^2 * ((1 + (y/r)^2) * (1 + (z/s)^2)) := by
  have h := two_squares r s (y/r) (-(z/s))
  rw [mul_div_cancel₀ _ hr, mul_neg, mul_div_cancel₀ _ hs, ← sub_eq_add_neg, neg_sq] at h
  rw [line_distance]
  calc
    _ ≤ (q-t)^2 + (q-t)^2 * ((y/r)^2 + (z/s)^2) :=
      add_le_add_right (h.trans (mul_le_mul_of_nonneg_right hg
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))) _
    _ ≤ (q-t)^2 + (q-t)^2 * ((y/r)^2 + (z/s)^2) + ((q-t)*(y/r)*(z/s))^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by ring

/-- The exact Vandermonde weight and the k-fold quadratic loss at each
integration variable. No assumption on the number of lines is necessary. -/
theorem norm_line_alternants {k : ℕ} (e : Fin k ↪ Fin (k+2)) (q y r : Fin k → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, r i ≠ 0)
    (hb : ∀ i, (1+q i)^2 + (r i)^2 ≤ 121)
    (hg : ∀ i j, q i ≠ q j → (r i)^2 + (r j)^2 ≤ (q i - q j)^2) :
    let x := fun i => linePoint (q i) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det‖ ≤
      2 * 121 ^ k * (∏ i, (1 + (y i / r i)^2) ^ k) *
        (∏ i, ∏ j ∈ Ioi i, if q j = q i then (y j - y i)^2 else (q j - q i)^2) := by
  refine norm_alternants_le (fun i => linePoint (q i) (y i)) e (fun i => 1 + (y i / r i)^2)
    (fun i j => if q j = q i then (y j - y i)^2 else (q j - q i)^2) 121
    (fun i => line_one_norm _ (hq i) (hr i) (hb i)) ?_
  intro i j _
  rw [mul_comm (1 + (y i / r i)^2)]
  by_cases h : q j = q i
  · rw [ite_eq_left h, line_distance, h, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))
  rw [ite_eq_right h]
  exact line_cross _ _ (hr j) (hr i) (hg j i h)

end Erdos699.Peaks.Eight.FourPoint
