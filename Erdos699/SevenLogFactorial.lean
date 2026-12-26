module

public import Mathlib

/-!
# Uniform logarithmic error for factorials at rational frequencies

The tangent bound for x log x - x controls both the integer factorial
sum and the cost of rounding a positive argument down. The second
estimate spreads a logarithmic loss over all indices above a threshold.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Real

private noncomputable def mainTerm (x : ℝ) := x * log x - x

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mainTerm x + (y-x)*log x ≤ mainTerm y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have ht := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp h)
  unfold mainTerm
  linarith only [ht]

private lemma integer_bounds (k : ℕ) (hk : 1 ≤ k) :
    mainTerm k + 1 ≤ log (k.factorial : ℝ) ∧
    log (k.factorial : ℝ) ≤ mainTerm k + 1 + log k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [mainTerm]
  | succ k hk ih =>
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    have hp' : 0 < (k:ℝ)+1 := by positivity
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hp'.ne' hf.ne']
    exact ⟨by linarith only [ih.1, tangent hp' hp],
           by linarith only [ih.2, tangent hp hp']⟩

theorem log_factorial (N : ℕ) (z : ℝ) (hz : 0 < z) (h : z ≤ N) (hn : 1 ≤ N) :
    |Real.log (⌊z⌋₊.factorial : ℝ) - (z*Real.log z - z)| ≤ 1 + Real.log N := by
  have hN := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  change |log (⌊z⌋₊.factorial : ℝ) - mainTerm z| ≤ 1 + log N
  rw [abs_le]
  rcases lt_or_ge z 1 with hsmall | hlarge
  · rw [Nat.floor_eq_zero.mpr hsmall, Nat.factorial_zero, Nat.cast_one, log_one]
    have hl := tangent (by norm_num : (0:ℝ) < 1) hz
    simp only [mainTerm, log_one] at hl
    have hu := mul_nonpos_of_nonneg_of_nonpos hz.le (log_nonpos hz.le hsmall.le)
    unfold mainTerm
    constructor <;> linarith only [hz,hl,hu,hN]
  · let k := ⌊z⌋₊
    have hk : 1 ≤ k := Nat.le_floor (by simpa using hlarge)
    have hp : 0 < (k : ℝ) := by exact_mod_cast hk
    have h₁ : (k : ℝ) ≤ z := Nat.floor_le hz.le
    have h₂ : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
    have hklog := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
    have hup := mul_le_mul (show z - (k:ℝ) ≤ 1 by linarith only [h₂])
      (log_le_log hz h) (log_nonneg hlarge) zero_le_one
    have hlo := mul_nonneg (sub_nonneg.mpr h₁) hklog
    obtain ⟨hleft,hright⟩ := integer_bounds k hk
    change -(1 + log N) ≤ log (k.factorial : ℝ) - mainTerm z ∧
      log (k.factorial : ℝ) - mainTerm z ≤ 1 + log N
    exact ⟨by linarith only [hleft,hup,tangent hz hp],
           by linarith only [hright,hlo,tangent hp hz,log_le_log hp (h₁.trans h)]⟩

theorem log_budget (S t r h : ℕ) (hs : 0 < S) (ht : 0 < t) (hr : t ≤ r)
    (he : 4*S*t ≤ 2^h) :
    (t : ℝ)*(1+Real.log ((S:ℝ)*r)) ≤ (r:ℝ)*h*Real.log 2 := by
  have hS : 0 < (S:ℝ) := by exact_mod_cast hs
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have hTR : (t:ℝ) ≤ r := by exact_mod_cast hr
  have hR := hT.trans_le hTR
  have h4 : (1:ℝ) ≤ log 4 := by
    have hz := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hz
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [hz]
  have hex : 4*((S:ℝ)*t) ≤ 2^h := by rw [← mul_assoc]; exact_mod_cast he
  have hlog := log_le_log (by positivity) hex
  rw [log_mul (by norm_num) (mul_pos hS hT).ne', log_pow] at hlog
  have hbase : 1 + log ((S:ℝ)*t) ≤ h*log 2 := by linarith only [h4,hlog]
  have hpos : 0 ≤ log ((S:ℝ)*t) := log_nonneg (by exact_mod_cast Nat.mul_pos hs ht)
  have hratio := log_le_sub_one_of_pos (div_pos hR hT)
  rw [log_div hR.ne' hT.ne'] at hratio
  have hmul := (le_div_iff₀ hT).mp (le_sub_iff_add_le.mp hratio)
  calc
    _ ≤ (t:ℝ)*log ((S:ℝ)*t) + r := by
      rw [log_mul hS.ne' hR.ne',log_mul hS.ne' hT.ne']
      linarith only [hmul]
    _ ≤ (r:ℝ)*log ((S:ℝ)*t) + r :=
      add_le_add_left (mul_le_mul_of_nonneg_right hTR hpos) _
    _ = (r:ℝ)*(1+log ((S:ℝ)*t)) := by ring
    _ ≤ (r:ℝ)*(h*log 2) := mul_le_mul_of_nonneg_left hbase hR.le
    _ = _ := (mul_assoc _ _ _).symm

end Erdos699.Seven.Analytic
