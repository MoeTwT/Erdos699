module

public import Erdos699.EightFourLocalLoss
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scale and logarithmic identity used by the four-pole estimates
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Real Six2061
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

theorem choose_scale {n : ℕ} (hn : 2^100000000 ≤ n) :
    ∃ R : ℕ, 5000 ≤ R ∧ 12185*(R:ℝ) ≤ log n ∧ log n < 12185*((R:ℝ)+1) := by
  have hb : (2:ℝ)^100000000 ≤ n := by
    have he := Nat.cast_le (α:=ℝ) |>.2 hn
    rwa [Nat.cast_pow, Nat.cast_ofNat] at he
  have hl := log_le_log (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hl
  have h₀ : 5000 ≤ log n / 12185 := by linarith only [hl,log_two_bounds.1]
  let R := ⌊log n / 12185⌋₊
  have hu : log n / 12185 < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : (R:ℝ) ≤ log n / 12185 := Nat.floor_le (by linarith only [h₀])
  have hR : (5000:ℝ) ≤ R := by
    by_contra! h
    have : R < 5000 := by exact_mod_cast h
    have ht : (R:ℝ)+1 ≤ 5000 := by exact_mod_cast (show R+1 ≤ 5000 by omega)
    exact (not_lt_of_ge h₀) (hu.trans_le ht)
  exact ⟨R,by exact_mod_cast hR,by linarith only [hd],by linarith only [hu]⟩

theorem volume_pos {R : ℕ} (hR : 0 < R) : 0 < volume R := by
  unfold volume
  positivity

theorem log_gap {q : ℚ} (hq : q ≠ 0) :
    log (q.num.natAbs:ℝ) - log |(q:ℝ)| = log (q.den:ℝ) := by
  have hu : (q.num:ℝ) ≠ 0 := by exact_mod_cast (Rat.num_ne_zero.mpr hq)
  have hv : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hd : |(q.den:ℝ)| = (q.den:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Rat.cast_def, abs_div, hd,
    log_div (abs_ne_zero.mpr hu) hv, Nat.cast_natAbs, Int.cast_abs]
  ring

end Erdos699.Peaks.Eight.FourPoint.Local
