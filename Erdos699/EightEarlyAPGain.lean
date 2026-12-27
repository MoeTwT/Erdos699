module

public import Erdos699.EightEarlyAPPack
public import Erdos699.EightEarlyAPMass

/-!
# Common-divisor gain for the two adjacent forms of ratio one to two
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic Real
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

private theorem comparison :
    4 * log (800000:ℝ) + 13 * log 2 ≤ 4 * log 7905791 := by
  have h := log_le_log (show (0:ℝ) < 800000^4*2^13 by positivity)
    (show (800000:ℝ)^4*2^13 ≤ 7905791^4 by norm_num)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  norm_num at h
  exact h

def fee (r : ℕ) := small (360*r) 180 * Nat.lcmUpto (2*r) * (60*r+1)

theorem fee_pos (r : ℕ) : 0 < fee r :=
  Nat.mul_pos (Nat.mul_pos (small_pos _ _) (Nat.lcmUpto_pos _)) (by omega)

theorem gain {r : ℕ} (hr : 77155 ≤ r) :
    fee r * 800000^r ≤ pack (360*r) (doubleCarry (60*r) (120*r) (180*r)) := by
  have hN : 0 < 360*r := by omega
  have hlog := log_budget 360 77155 r 27 (by decide) (by decide) hr (by decide)
  have hm := log_le_log (show 0 < (small (360*r) 180:ℝ) by exact_mod_cast small_pos _ _)
    (show (small (360*r) 180:ℝ) ≤ ((360*r:ℕ):ℝ)^(180+1) by exact_mod_cast small_le hN 180)
  rw [log_pow] at hm
  have hc := Cheb39.lcm_sharp (2*r)
  have hy := log_le_log (show 0 < ((60*r+1:ℕ):ℝ) by positivity)
    (show ((60*r+1:ℕ):ℝ) ≤ ((360*r:ℕ):ℝ) by exact_mod_cast (by omega : 60*r+1 ≤ 360*r))
  have hg := pack_bound hr
  have hd := mul_le_mul_of_nonneg_left comparison (Nat.cast_nonneg (α:=ℝ) r)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (log_le_log_iff (by exact_mod_cast Nat.mul_pos (fee_pos r) (Nat.pow_pos (by decide : 0 < 800000)))
    (by exact_mod_cast pack_pos _ _)).mp
  have hs : (0:ℝ) < small (360*r) 180 := by exact_mod_cast small_pos _ _
  have hl : (0:ℝ) < Nat.lcmUpto (2*r) := by exact_mod_cast Nat.lcmUpto_pos _
  rw [fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hs.ne' hl.ne',log_pow]
  norm_num only [Cheb39.rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_div,
    Rat.cast_ofNat] at hm hc hlog hg hy ⊢
  linarith only [hm,hc,hlog,hg,hy,hd,hp]

end Erdos699.Peaks.Eight.AP.Interval
