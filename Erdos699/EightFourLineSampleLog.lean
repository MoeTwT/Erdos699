module

public import Erdos699.EightFourToeplitzLog
public import Erdos699.EightFourRealMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic estimate for the sampled single-line majorant

The error includes the whole Toeplitz product as well as the two
sampling factors L^l and l!. Neither error depends on the chosen line.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Real
set_option maxHeartbeats 2200000

private theorem sample_count_pos {L l : ℕ} (hl : l ≤ L) :
    0 < (L:ℝ)^l := by
  rcases Nat.eq_zero_or_pos l with rfl | h
  · simp
  · have ht := h.trans_le hl
    positivity

private theorem fac_pos (l : ℕ) : 0 < (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _

theorem lineSample_pos {R : ℝ} (hr : 0 < R) (l d : ℕ) : 0 < lineSampleConstant R l d := by
  unfold lineSampleConstant
  exact mul_pos (by positivity) (mul_pos (sample_count_pos (Nat.le_add_left l d))
    (mul_pos (fac_pos _) (Toeplitz.product_pos ..)))

theorem lineSample_log {S L l : ℕ} {R : ℝ}
    (hr : 0 < R) (hS : 0 < S) (hl : l ≤ L) (hL : L ≤ S) :
    log (lineSampleConstant R l (L-l)) ≤
      (S:ℝ)^2 * J ((l:ℝ)/S) R ((L:ℝ)/S) + (l:ℝ)*(13/6 + 2*log S) := by
  let d := L-l
  have hd : d + l = L := Nat.sub_add_cancel hl
  have hde : (d:ℝ) + l = L := by exact_mod_cast hd
  have hs : 0 < (S:ℝ) := by positivity
  have hq : (L:ℝ)^l ≤ (S:ℝ)^l := by exact_mod_cast Nat.pow_le_pow_left hL l
  have hf : (l.factorial:ℝ) ≤ (S:ℝ)^l := by
    exact_mod_cast (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left (hl.trans hL) l)
  have h₁ := log_le_log (sample_count_pos hl) hq
  have h₂ := log_le_log (fac_pos l) hf
  rw [log_pow (S:ℝ)] at h₁ h₂
  have h₃ := (abs_le.mp (Toeplitz.log_terms_bounds d l)).2
  have h₄ := Toeplitz.log_with_scale hr l d
  rw [hde] at h₄
  change log (lineSampleConstant R l d) ≤ _
  rw [lineSampleConstant, hd, log_mul (by positivity)
    (mul_pos (sample_count_pos hl) (mul_pos (fac_pos _) (Toeplitz.product_pos ..))).ne',
    log_mul (sample_count_pos hl).ne' (mul_pos (fac_pos _) (Toeplitz.product_pos ..)).ne',
    log_mul (fac_pos _).ne' (Toeplitz.product_pos ..).ne',
    ← J_scale hs, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  linarith only [h₁,h₂,h₃,h₄]

theorem groupCost_positive {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (q : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (k l L : ℕ) :
    0 < groupCost q r ρ t m k l L := by
  unfold groupCost linePrice
  exact mul_pos (div_pos (pow_pos hρ _) (pow_pos (exp_pos _) _)) (lineSample_pos hr _ _)

theorem group_log {q r ρ : ℝ} {t : Fin 4 → ℝ} {m : Fin 4 → ℕ} {k l L S : ℕ}
    (hr : 0 < r) (hρ : 0 < ρ) (hS : 0 < S) (hk : l ≤ k) (hl : l ≤ L) (hL : L ≤ S) :
    log (groupCost q r ρ t m k l L) ≤
      (l:ℝ)*(k-(l:ℝ))*log ρ - l*poleRate q t m +
      (S:ℝ)^2 * J ((l:ℝ)/S) r ((L:ℝ)/S) + (l:ℝ)*(13/6 + 2*log S) := by
  rw [groupCost, linePrice, log_mul (by positivity) (lineSample_pos hr _ _).ne',
    log_div (by positivity) (by positivity), log_pow, log_pow, log_exp, Nat.cast_mul,
    Nat.cast_sub hk, add_assoc]
  exact add_le_add le_rfl (lineSample_log hr hS hl hL)

theorem groupCost_log {c q r ρ : ℝ} {t : Fin 4 → ℝ} {m : Fin 4 → ℕ} {k l L S : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hρ : 0 < ρ) (hS : 0 < S) (hk : l ≤ k) (hl : l ≤ L)
    (hL : L ≤ S) :
    log ((6*c)^l * groupCost q r ρ t m k l L) ≤
      (l:ℝ)*(log (6*c) - poleRate q t m) + (l:ℝ)*(k-(l:ℝ))*log ρ +
      (S:ℝ)^2 * J ((l:ℝ)/S) r ((L:ℝ)/S) + (l:ℝ)*(13/6 + 2*log S) := by
  rw [log_mul (by positivity) (groupCost_positive hr hρ q t m k l L).ne', log_pow]
  linarith only [group_log (q:=q) (t:=t) (m:=m) hr hρ hS hk hl hL]

end Erdos699.Peaks.Eight.FourPoint
