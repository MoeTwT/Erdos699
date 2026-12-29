module

public import Erdos699.EightQuintElim

/-!
# Evaluation of the univariate remainder

A vanishing sum of powers of a positive integer with strictly smaller
signed coefficients has all its coefficients zero. Reduce modulo the
integer to remove the constant term, then cancel one power and repeat.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset

set_option Elab.async false

private theorem power_escape_aux {n k : ℕ} (h : ℕ → ℤ)
    (hb : ∀ i ∈ range k, (h i).natAbs < n)
    (hz : (∑ i ∈ range k, h i * (n : ℤ)^i) = 0) : ∀ i ∈ range k, h i = 0 := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    have hlt := hb 0 (mem_range.mpr (Nat.succ_pos k))
    have hn : (n : ℤ) ≠ 0 := by omega
    rw [sum_range_succ', pow_zero, mul_one] at hz
    simp_rw [pow_succ, ← mul_assoc] at hz
    rw [← sum_mul] at hz
    have hdiv : (n : ℤ) ∣ h 0 := by
      rw [eq_neg_of_add_eq_zero_right hz]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have h₀ : h 0 = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hlt)
    rw [h₀, add_zero] at hz
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (fun j => h (j + 1))
        (fun j hj => hb _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))))
        ((mul_eq_zero.mp hz).resolve_right hn) i
        (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)))

set_option exponentiation.threshold 1000000000 in
private theorem power_bound {a n : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n) : a^160000 < n :=
  (Nat.pow_lt_pow_right ha (by decide : 160000 < 100000000)).trans_le hn

theorem power_escape {n : ℕ} (hn : 2^100000000 ≤ n) (h : ℕ → ℤ)
    (hb : ∀ i ∈ range 26, (h i).natAbs ≤ 2^160000)
    (hz : (∑ i ∈ range 26, h i * (n : ℤ)^i) = 0) : ∀ i ∈ range 26, h i = 0 := by
  have hlt := power_bound (by decide : 1 < 2) hn
  exact power_escape_aux h (fun i hi => (hb i hi).trans_lt hlt) hz

end Erdos699.Peaks.Eight.Quint
