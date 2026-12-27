module

public import Erdos699.EightFourLineSampleLog
public import Erdos699.EightFourRealArch
public import Erdos699.EightFourArchTangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining the three sampled lines at the scale of the exceptional row

The factor 2·121^k, all line amplitudes, the two counting factors per
line and the logarithmic Toeplitz errors together cost at most
245/1000000 times kS after removing the main term of the first amplitude.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Arch
open Real Finset
set_option maxHeartbeats 2500000
set_option Elab.async false

def amplitude (n : ℕ) : Fin 3 → ℝ := ![(n:ℝ)-1,1,2]

theorem amplitude_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin 3) : 0 < amplitude n i := by
  fin_cases i <;> norm_num [amplitude]
  omega

private theorem amplitude_log {n R : ℕ} (hn : 2 ≤ n)
    (hu : log n < 12185*((R:ℝ)+1)) (i : Fin 3) :
    log (amplitude n i) ≤ (if i=0 then 12185*(R:ℝ) else 0) + 12185 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  fin_cases i
  · change log ((n:ℝ)-1) ≤ 12185*(R:ℝ)+12185
    have h := log_le_log (show (0:ℝ)<n-1 by linarith only [hn'])
      (show (n:ℝ)-1 ≤ n by linarith)
    linarith only [h,hu]
  · change log 1 ≤ 0+12185
    norm_num
  · change log 2 ≤ 0+12185
    linarith only [log_two_lt_d9]

theorem overhead {S : ℝ} (hs : 50000000 ≤ S) :
    log 2 + log 121 + log 6 + 12185 + 13/6 + 2*log S ≤ S*(245/1000000) := by
  have hS : 0 < S := by linarith only [hs]
  have hx := log_le_sub_one_of_pos (show 0 < S/50000000 by positivity)
  rw [log_div hS.ne' (by norm_num)] at hx
  have ha := log_le_log (by norm_num : (0:ℝ)<50000000) (by norm_num : (50000000:ℝ) ≤ 2^26)
  have hb := log_le_log (by norm_num : (0:ℝ)<121) (by norm_num : (121:ℝ) ≤ 2^7)
  have hc := log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ) ≤ 2^3)
  rw [log_pow, Nat.cast_ofNat] at ha hb hc
  linarith only [hs,hx,ha,hb,hc,log_two_lt_d9]

theorem size_mu (R : ℕ) : ((10000*R:ℕ):ℝ)*μ = ((432*R:ℕ):ℝ) := by
  unfold μ
  push_cast
  ring

theorem proportions {R : ℕ} (hR : 5000 ≤ R) {l : Fin 3 → ℕ} (hl : ∑ i, l i = 432*R) :
    ∑ i, (l i:ℝ) / ((10000*R:ℕ):ℝ) = μ := by
  have hr : 0 < R := by omega
  rw [← sum_div, ← Nat.cast_sum, hl, ← size_mu]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem line_scale {R : ℕ} (hR : 0 < R) (i : Fin 3) :
    (L R i:ℝ)/((10000*R:ℕ):ℝ) = α i := by
  unfold L α
  push_cast
  exact mul_div_mul_right _ _ (by positivity : (R:ℝ) ≠ 0)

private theorem line_upper (R : ℕ) (i : Fin 3) : L R i ≤ 10000*R := by
  refine Nat.mul_le_mul_right R ?_
  fin_cases i <;> decide

private theorem scale_rate {R : ℕ} {m : Fin 4 → ℕ}
    (h0 : m 0=2516*R) (h1 : m 1=2392*R) (h2 : m 2=2639*R) (h3 : m 3=2453*R)
    (i : Fin 3) :
    ((10000*R:ℕ):ℝ)*b i =
      (if i=0 then 12185*(R:ℝ) else 0) - poleRate (q i) pole m := by
  have he (j : Fin 4) : ((10000*R:ℕ):ℝ) * w j = (m j:ℝ) := by
    fin_cases j
    · change ((10000*R:ℕ):ℝ) * (2516/10000) = (m 0:ℝ)
      rw [h0]
      push_cast
      ring
    · change ((10000*R:ℕ):ℝ) * (2392/10000) = (m 1:ℝ)
      rw [h1]
      push_cast
      ring
    · change ((10000*R:ℕ):ℝ) * (2639/10000) = (m 2:ℝ)
      rw [h2]
      push_cast
      ring
    · change ((10000*R:ℕ):ℝ) * (2453/10000) = (m 3:ℝ)
      rw [h3]
      push_cast
      ring
  rw [b, mul_sub, mul_sum, poleRate]
  congr 1
  · split
    · unfold h
      push_cast
      ring
    · exact mul_zero _
  · exact sum_congr rfl fun j _ => by rw [← mul_assoc, he]

private theorem scale_term {S : ℝ} (hs : 0 < S) (B T U a M x : ℝ) :
    S^2 * term B T U a M (x/S) =
      x*(S*B) + x*(S*M-x)*log U + S^2*J (x/S) T a := by
  unfold term
  field_simp

theorem one_line {n R : ℕ} {m : Fin 4 → ℕ} (hn : 2 ≤ n) (hR : 5000 ≤ R)
    (hu : log n < 12185*((R:ℝ)+1))
    (h0 : m 0=2516*R) (h1 : m 1=2392*R) (h2 : m 2=2639*R) (h3 : m 3=2453*R)
    (i : Fin 3) {l : ℕ} (hl : l ≤ 432*R) :
    log ((6*amplitude n i)^l * groupCost (q i) (r i) (ρ i) pole m (432*R) l (L R i)) ≤
      ((10000*R:ℕ):ℝ)^2 * term (b i) (r i) (ρ i) (α i) μ ((l:ℝ)/((10000*R:ℕ):ℝ)) +
      (l:ℝ) * (log 6 + 12185 + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
  have hr : 0 < R := by omega
  have hs : 0 < ((10000*R:ℕ):ℝ) := by positivity
  have hc := amplitude_pos hn i
  have hv := groupCost_log (q:=q i) (t:=pole) (m:=m) hc (line_r_pos i) (rho_pos i)
    (by positivity : 0 < 10000*R) hl (hl.trans (line_order R i)) (line_upper R i)
  rw [line_scale hr i, log_mul (by norm_num) hc.ne'] at hv
  refine hv.trans ?_
  rw [scale_term hs, size_mu, scale_rate h0 h1 h2 h3]
  have ha := mul_le_mul_of_nonneg_left (amplitude_log hn hu i) (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [ha]

end Erdos699.Peaks.Eight.FourPoint.Arch
