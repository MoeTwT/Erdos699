module

public import Erdos699.EightSix2061Four
public import Erdos699.EightSix2061Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From real losses at 2, 3, and 7 to the integer box estimate

The proportions of rows assigned to each local minor can be chosen
independently at the three primes. The proof bounds every choice, so
selecting a maximizer is unnecessary.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Six2061
open Real

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem ceil_sq (x t : ℕ) (ht : 0 < t) :
    x*x ≤ 4*t * ((x*x + 4*t - 1) / (4*t)) := by
  have h := Nat.mod_add_div (x*x + 4*t - 1) (4*t)
  have h' := Nat.mod_lt (x*x + 4*t - 1) (show 0 < 4*t by omega)
  omega

theorem peak_bound {s : ℝ} (hs : s ≤ 1) (x t : ℕ) (ht : 0 < t) :
    (x : ℝ)*s - t*s^2 ≤ (peak x t : ℝ) := by
  unfold peak
  split
  next hx =>
    rw [Nat.cast_sub (by omega : t ≤ x)]
    have hz : 2*(t:ℝ) ≤ x := by exact_mod_cast hx
    have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz)
    have hq := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg (1-s))
    linarith only [hp,hq]
  next =>
    have hc : (x:ℝ)*x ≤ 4*t*(((x*x + 4*t - 1)/(4*t) : ℕ) : ℝ) := by
      exact_mod_cast ceil_sq x t ht
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(t:ℝ))).mp
    linarith only [hc,sq_nonneg ((x:ℝ)-2*t*s)]

private theorem shifted {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (u a t : ℕ) (ht : 0 < t) :
    ((u:ℝ) - 12185000*a)*s - t*s^2 ≤ (peak (u-12185000*a) t : ℝ) := by
  have he : (u:ℝ) - 12185000*a ≤ ((u-12185000*a : ℕ) : ℝ) := by
    have hq : u ≤ u-12185000*a+12185000*a := by omega
    rw [sub_le_iff_le_add]
    exact_mod_cast hq
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right he hs.1) le_rfl)
    (peak_bound hs.2 _ _ ht)

def lossTwo (a : ℕ) (s : ℝ) : ℝ :=
  s * (5155/10000 * log 8 - 12185/10000 * (a/1000000 : ℝ)) +
    (1-s) * (4845/10000 * log 2) -
    432/10000 * log 2 * (3*s^2+(1-s)^2)

def lossThree (b : ℕ) (s : ℝ) : ℝ :=
  s * (4969/10000 * log 9 - 12185/10000 * (b/1000000 : ℝ)) -
    432/10000 * log 9 * s^2

def lossSeven (d : ℕ) (s : ℝ) : ℝ :=
  s * (4908/10000 * log 7 - 12185/10000 * (d/1000000 : ℝ)) -
    432/10000 * log 7 * s^2

private theorem bound_two (a : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    10000000000000 * lossTwo a s ≤ 3058858510185 +
      (peak (7960102225740 - 12185000*a) 1197758327040 : ℝ) := by
  have hl : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_right log_two_bounds.2 hs.1
  have h₂ := mul_le_mul_of_nonneg_right log_two_bounds.2 (sub_nonneg.mpr hs.2)
  have h₃ := mul_le_mul_of_nonneg_right log_two_bounds.1
    (show 0 ≤ 3*s^2+(1-s)^2 by positivity)
  have h₄ := shifted hs 7960102225740 a 1197758327040 (by decide)
  norm_num only [Nat.cast_ofNat] at h₄
  unfold lossTwo
  rw [hl]
  linarith only [h₁,h₂,h₃,h₄]

private theorem bound_three (b : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    10000000000000 * lossThree b s ≤
      (peak (10918008928082 - 12185000*b) 949201017264 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_right log_nine_bounds.2 hs.1
  have h₂ := mul_le_mul_of_nonneg_right log_nine_bounds.1 (sq_nonneg s)
  have h₃ := shifted hs 10918008928082 b 949201017264 (by decide)
  norm_num only [Nat.cast_ofNat] at h₃
  unfold lossThree
  linarith only [h₁,h₂,h₃]

private theorem bound_seven (d : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    10000000000000 * lossSeven d s ≤
      (peak (9550527016200 - 12185000*d) 840633184368 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_right log_seven_bounds.2 hs.1
  have h₂ := mul_le_mul_of_nonneg_right log_seven_bounds.1 (sq_nonneg s)
  have h₃ := shifted hs 9550527016200 d 840633184368 (by decide)
  norm_num only [Nat.cast_ofNat] at h₃
  unfold lossSeven
  linarith only [h₁,h₂,h₃]

theorem real_loss_le_price (a b d : ℕ) {s t u : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    10000000000000 * (lossTwo a s + lossThree b t + lossSeven d u) ≤
      (price a b d : ℝ) := by
  have h := add_le_add (add_le_add (bound_two a hs) (bound_three b ht)) (bound_seven d hu)
  rw [mul_add, mul_add]
  change _ ≤ ((3058858510185 + peak (7960102225740 - 12185000*a) 1197758327040 +
    peak (10918008928082 - 12185000*b) 949201017264 +
    peak (9550527016200 - 12185000*d) 840633184368 : ℕ) : ℝ)
  simp only [Nat.cast_add, Nat.cast_ofNat]
  exact h

theorem price_of_real_loss {a b d : ℕ} {s t u : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h : (337574:ℝ)/1000000 ≤ lossTwo a s + lossThree b t + lossSeven d u) :
    3375740000000 ≤ price a b d := by
  have hl : (3375740000000:ℝ) ≤ (price a b d : ℝ) :=
    le_trans (by linarith only [h]) (real_loss_le_price a b d hs ht hu)
  exact_mod_cast hl

end Erdos699.Peaks.Eight.Six2061
