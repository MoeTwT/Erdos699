module

public import Erdos699.SevenLogFactorial
import all Erdos699.SevenLogFactorial

/-!
# A factorial estimate with half a logarithm of the actual argument

The index before taking a floor can be a small fraction of the total
degree. Stirling's sequence controls the integer error, and comparison
with the next factorial handles every point up to the next jump.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Real Stirling

set_option maxHeartbeats 1600000

private theorem integer_stirling (k : ℕ) (hk : 1 ≤ k) :
    mainTerm k + log k / 2 + 11/12 ≤ log (k.factorial : ℝ) ∧
    log (k.factorial : ℝ) ≤ mainTerm k + log k / 2 + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp : 0 < ((m+1:ℕ):ℝ) := by positivity
  have h₁ := log_stirlingSeq_bounded_by_constant m
  have h₂ : log (stirlingSeq (m+1)) ≤ log (stirlingSeq 1) :=
    log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [stirlingSeq_one, log_div (exp_pos _).ne' (by positivity), log_exp,
    log_sqrt (by norm_num)] at h₂
  rw [log_stirlingSeq_formula, log_mul (by norm_num) hp.ne',
    log_div hp.ne' (exp_pos _).ne', log_exp] at h₁ h₂
  unfold mainTerm
  constructor <;> linarith only [h₁,h₂]

theorem log_factorial_sharp (x : ℝ) (hx : 1 ≤ x) :
    x * log x - x - log x / 2 ≤ log (⌊x⌋₊.factorial : ℝ) ∧
    log (⌊x⌋₊.factorial : ℝ) ≤ x * log x - x + log x / 2 + 1 := by
  let k := ⌊x⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hx)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h₁ : (k:ℝ) ≤ x := Nat.floor_le hx₀.le
  have h₂ : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have h₃ := integer_stirling k hk
  have h₄ := (integer_stirling (k+1) (by omega)).1
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, log_mul (by positivity) hf.ne'] at h₄
  have hl : log ((k:ℝ)+1) ≤ log x + 1 := by
    have hs := log_le_log (by positivity : 0 < (k:ℝ)+1)
      (show (k:ℝ)+1 ≤ 2*x by linarith only [h₁,hx])
    rw [log_mul (by norm_num) hx₀.ne'] at hs
    linarith only [hs, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlo := (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₂.le)
    (log_nonneg hx)) : mainTerm x ≤ _).trans (tangent hx₀ (by positivity))
  have hup := (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₁)
    (log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk))) : mainTerm k ≤ _).trans
    (tangent hp hx₀)
  change mainTerm x - log x / 2 ≤ log (k.factorial : ℝ) ∧
    log (k.factorial : ℝ) ≤ mainTerm x + log x / 2 + 1
  exact ⟨by linarith only [h₄,hlo,hl], by linarith only [h₃.2,hup,log_le_log hp h₁]⟩

end Erdos699.Seven.Analytic
