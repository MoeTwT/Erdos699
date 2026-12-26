module

public import Erdos699.SevenFourCoefficients
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Uniform estimates for half-integral binomial coefficients

These bounds also apply beyond the integral part of the upper argument.
-/

@[expose] public section
namespace Erdos699.Seven.Four

private theorem step (a : ℚ) (j : ℕ) :
    ((j : ℚ) + 1) * |Ring.choose a (j+1)| = |Ring.choose a j| * |a-j| := by
  have h := Ring.choose_smul_choose a (Nat.le_succ j)
  rw [nsmul_eq_mul, show j.succ-j = 1 by omega, Ring.choose_one_right,
    ← Nat.choose_symm (Nat.le_succ j), show j.succ-j = 1 by omega, Nat.choose_one_right,
    Nat.cast_succ] at h
  rw [← abs_mul, ← h, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ j+1)]

theorem choose_half_le {A j : ℕ} (hj : j ≤ A+1) :
    |Ring.choose (half A) j| ≤ ((A+1).choose j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ A := by omega
    have hjq : (j : ℚ) ≤ A := by exact_mod_cast hj'
    have h : |half A - j| ≤ (((A+1-j : ℕ)) : ℚ) := by
      unfold half
      rw [Nat.cast_sub (by omega : j ≤ A+1), Nat.cast_succ]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < j+1)
    rw [step]
    calc
      _ ≤ ((A+1).choose j : ℚ) * ((A+1-j : ℕ) : ℚ) :=
        mul_le_mul (ih (by omega)) h (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_comm ((j : ℚ)+1)]
        exact_mod_cast (Nat.choose_succ_right_eq (A+1) j).symm

theorem choose_half_bound (A j : ℕ) : |Ring.choose (half A) j| ≤ 2^(A+1) := by
  induction j with
  | zero => simp only [Ring.choose_zero_right, abs_one]; exact one_le_pow₀ (by norm_num)
  | succ j ih =>
    by_cases hj : j+1 ≤ A+1
    · exact (choose_half_le hj).trans (by exact_mod_cast Nat.choose_le_two_pow (A+1) (j+1))
    have hjq : (A : ℚ) ≤ j := by exact_mod_cast (by omega : A ≤ j)
    have h : |half A - j| ≤ (j : ℚ)+1 := by
      unfold half
      have ha : 0 ≤ (A : ℚ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < j+1)
    rw [step, mul_comm ((j : ℚ)+1)]
    exact mul_le_mul ih h (abs_nonneg _) (by positivity)

end Erdos699.Seven.Four
