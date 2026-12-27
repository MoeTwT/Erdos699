module

public import Mathlib

/-!
# The archimedean height and the conversion to integer bounds

Keep the exponent of the row lower bound symbolic when taking its logarithm.
The three spare powers of the row absorb the additive constant in either sign.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight
open Real

set_option exponentiation.threshold 1000000000

private theorem log_floor {k n : ℕ} (hk : 2000 ≤ k) (hn : 2^k ≤ n) :
    (1000 : ℝ) ≤ log n := by
  have hreal : (2 : ℝ)^k ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have hb : (2000 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (1/2 : ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  exact (show (1000 : ℝ) = 2000 * (1/2) by norm_num).le.trans
    ((mul_le_mul hb ht (by norm_num) (Nat.cast_nonneg _)).trans hlog)

theorem arch_height {n : ℕ} (hn : 2^100000000 ≤ n) :
    (1000 : ℝ) ≤ Real.log n ∧
    Real.log (((n-1 : ℕ) : ℝ)^((2 : ℝ)/3) + 1) ≤ (2/3 : ℝ)*Real.log n + 1 := by
  refine ⟨log_floor (by decide) hn, ?_⟩
  have hp : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hn
  clear hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hp
  have hpos : (0 : ℝ) < n := by exact_mod_cast hp
  have hle : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc
    _ ≤ log (2 * (n : ℝ)^((2 : ℝ)/3)) := by
      apply Real.log_le_log (by positivity)
      rw [two_mul]
      exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num))
        (Real.one_le_rpow hn1 (by norm_num))
    _ = log 2 + (2/3 : ℝ) * log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hpos]
    _ ≤ _ := by linarith only [Real.log_two_lt_d9]

private theorem power_of_log {a b c d n s t : ℕ} (hn : 2^100000000 ≤ n)
    (h : (s : ℝ)*a*log 2 + 100*b*log 3 + 100*c*log 5 + (t : ℝ)*d*log 7 ≤
      200*log n+1200) :
    (2^a)^s * (3^b)^100 * (5^c)^100 * (7^d)^t ≤ n^203 := by
  have hl := (arch_height hn).1
  have hp : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hn
  clear hn
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  suffices ((2 : ℝ)^a)^s * ((3 : ℝ)^b)^100 * ((5 : ℝ)^c)^100 * ((7 : ℝ)^d)^t ≤
      (n : ℝ)^203 by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat, ← mul_assoc]
  linarith only [hl, h]

theorem outer_slack {a b c d n : ℕ} (hn : 2^100000000 ≤ n)
    (h : (40 : ℝ)*a*Real.log 2 + 100*b*Real.log 3 + 100*c*Real.log 5 + 100*d*Real.log 7 ≤
      200*Real.log n+1200) :
    (2^a)^40 * (3^b)^100 * (5^c)^100 * (7^d)^100 ≤ n^203 := by
  apply power_of_log hn
  simpa only [Nat.cast_ofNat] using h

theorem inner_slack {a b c d n : ℕ} (hn : 2^100000000 ≤ n)
    (h : (100 : ℝ)*a*Real.log 2 + 100*b*Real.log 3 + 100*c*Real.log 5 + 40*d*Real.log 7 ≤
      200*Real.log n+1200) :
    (2^a)^100 * (3^b)^100 * (5^c)^100 * (7^d)^40 ≤ n^203 := by
  apply power_of_log hn
  simpa only [Nat.cast_ofNat] using h

end Erdos699.CyclicEight
