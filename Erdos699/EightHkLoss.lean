module

public import Erdos699.EightHkBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Upper estimates for the local costs with variable pole multiplicities

Keeping the row scale out of the three expressions makes the rounding
argument independent of the chosen determinant order.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Parameters
open Real Six2061
set_option Elab.async false
set_option maxHeartbeats 3500000

def costTwo (p : Parameters) (a : ℕ) (s : ℝ) : ℝ :=
  s * (p.even * log 8 - p.h * ((a:ℝ)/1000000)) +
    (1-s) * (p.odd * log 2) - p.k * log 2 * (3*s^2+(1-s)^2)

def costThree (p : Parameters) (b : ℕ) (s : ℝ) : ℝ :=
  s * (p.three * log 9 - p.h * ((b:ℝ)/1000000)) - p.k * log 9 * s^2

def costSeven (p : Parameters) (d : ℕ) (s : ℝ) : ℝ :=
  s * (p.seven * log 7 - p.h * ((d:ℝ)/1000000)) - p.k * log 7 * s^2

private theorem shifted {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (u v a t : ℕ) (ht : 0 < t) :
    ((u:ℝ) - v - a)*s - t*s^2 ≤ (Six2061.peak (u-v-a) t : ℝ) := by
  have he : (u:ℝ) - v - a ≤ ((u-v-a:ℕ):ℝ) := by
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show u ≤ u-v-a+a+v by omega)
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right he hs.1) le_rfl)
    (peak_bound hs.2 _ _ ht)

private theorem bound_two (p : Parameters) (a : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * p.costTwo a s ≤
      ((p.odd * 693147181 - p.k * 693147180:ℕ):ℝ) +
      (Six2061.peak (p.even * 2079441543 + 2*(p.k*693147180) -
        p.odd*693147181 - (p.h*1000)*a) (4*(p.k*693147180)) : ℝ) := by
  have hk := p.hk
  have ho := p.hkodd
  have hl : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_right log_two_bounds.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.even) hs.1)
  have h₂ := mul_le_mul_of_nonneg_right log_two_bounds.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.odd) (sub_nonneg.mpr hs.2))
  have h₃ := mul_le_mul_of_nonneg_right log_two_bounds.1
    (show 0 ≤ p.k * (3*s^2+(1-s)^2) by positivity)
  have h₄ := shifted hs (p.even * 2079441543 + 2*(p.k*693147180))
    (p.odd*693147181) ((p.h*1000)*a) (4*(p.k*693147180)) (by omega)
  rw [Nat.cast_sub (show p.k * 693147180 ≤ p.odd * 693147181 by omega)]
  push_cast at h₄ ⊢
  unfold costTwo
  rw [hl]
  linarith only [h₁,h₂,h₃,h₄]

private theorem bound_three (p : Parameters) (b : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * p.costThree b s ≤
      (Six2061.peak (p.three*2197224578 - (p.h*1000)*b) (p.k*2197224577) : ℝ) := by
  have hk := p.hk
  have h₁ := mul_le_mul_of_nonneg_right log_nine_bounds.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.three) hs.1)
  have h₂ := mul_le_mul_of_nonneg_right log_nine_bounds.1
    (show 0 ≤ p.k*s^2 by positivity)
  have h₃ := shifted hs (p.three*2197224578) 0 ((p.h*1000)*b) (p.k*2197224577) (by omega)
  rw [Nat.sub_zero] at h₃
  push_cast at h₃
  unfold costThree
  linarith only [h₁,h₂,h₃]

private theorem bound_seven (p : Parameters) (d : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * p.costSeven d s ≤
      (Six2061.peak (p.seven*1945910150 - (p.h*1000)*d) (p.k*1945910149) : ℝ) := by
  have hk := p.hk
  have h₁ := mul_le_mul_of_nonneg_right log_seven_bounds.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.seven) hs.1)
  have h₂ := mul_le_mul_of_nonneg_right log_seven_bounds.1
    (show 0 ≤ p.k*s^2 by positivity)
  have h₃ := shifted hs (p.seven*1945910150) 0 ((p.h*1000)*d) (p.k*1945910149) (by omega)
  rw [Nat.sub_zero] at h₃
  push_cast at h₃
  unfold costSeven
  linarith only [h₁,h₂,h₃]

theorem bound (p : Parameters) (a b d : ℕ) {s t u : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * (p.costTwo a s + p.costThree b t + p.costSeven d u) ≤
      (p.price a b d : ℝ) := by
  have h := add_le_add (add_le_add (bound_two p a hs) (bound_three p b ht)) (bound_seven p d hu)
  rw [mul_add, mul_add]
  unfold price
  simp only [Nat.cast_add]
  exact h

end Erdos699.Peaks.Eight.Hk.Parameters
