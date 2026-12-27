module

public import Erdos699.EightEarlyAPPack
public import Erdos699.EightEarlyAPOddResidue

/-!
# The gain supplied by a shifted carry estimate
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Shift
open Erdos699.Seven.Analytic Real
set_option Elab.async false
set_option maxHeartbeats 1600000

def Bound (x y z G : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 2*(x+y+z) ≤ 360 ∧ 0 < G ∧
  ∃ L : ℕ, 10*G ≤ L ∧ ∀ r : ℕ, 75500 ≤ r →
    1 + log ((2*(x+y+z)*r:ℕ):ℝ) + r * log L ≤
      log (pack (2*(x+y+z)*r) (shifted (x*r) (y*r) (z*r)))

private theorem comparison {G L : ℕ} (hG : 0 < G) (hl : 10*G ≤ L) :
    4 * log (G:ℝ) + 13 * log 2 ≤ 4 * log L := by
  have h : G^4*2^13 ≤ L^4 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hl 4)
    rw [mul_pow,mul_comm]
    exact Nat.mul_le_mul_right _ (by decide)
  have ht := log_le_log (show (0:ℝ) < (G:ℝ)^4*2^13 by positivity)
    (show (G:ℝ)^4*2^13 ≤ (L:ℝ)^4 by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at ht
  norm_num at ht
  exact ht

def charge (S x r : ℕ) := small (S*r) 180 * Nat.lcmUpto (2*r) * (x*r+1)

theorem charge_pos (S x r : ℕ) : 0 < charge S x r :=
  Nat.mul_pos (Nat.mul_pos (small_pos _ _) (Nat.lcmUpto_pos _)) (by omega)

theorem gain {x y z G r : ℕ} (hb : Bound x y z G) (hr : 75500 ≤ r) :
    charge (2*(x+y+z)) x r * G^r ≤ pack (2*(x+y+z)*r) (shifted (x*r) (y*r) (z*r)) := by
  obtain ⟨hx,hy,hz,hS,hG,L,hL,hb⟩ := hb
  let S := 2*(x+y+z)
  have hs : 0 < S := by unfold S;omega
  have hr0 : 0 < r := by omega
  have hN : 0 < S*r := Nat.mul_pos hs hr0
  have hv : x*r+1 ≤ S*r :=
    (Nat.mul_lt_mul_of_pos_right (by unfold S;omega : x < S) hr0)
  have hlog := log_budget S 75500 r 27 hs (by decide) hr (by unfold S;omega)
  have hm := log_le_log (show 0 < (small (S*r) 180:ℝ) by exact_mod_cast small_pos _ _)
    (show (small (S*r) 180:ℝ) ≤ ((S*r:ℕ):ℝ)^(180+1) by exact_mod_cast small_le hN 180)
  rw [log_pow] at hm
  have hc := Cheb39.lcm_sharp (2*r)
  have hu := log_le_log (show 0 < ((x*r+1:ℕ):ℝ) by positivity)
    (show ((x*r+1:ℕ):ℝ) ≤ ((S*r:ℕ):ℝ) by exact_mod_cast hv)
  have hg := hb r hr
  have hd := mul_le_mul_of_nonneg_left (comparison hG hL) (Nat.cast_nonneg (α:=ℝ) r)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (log_le_log_iff (by exact_mod_cast Nat.mul_pos (charge_pos S x r) (Nat.pow_pos hG))
    (by exact_mod_cast pack_pos _ _)).mp
  have hsmall : (0:ℝ) < small (S*r) 180 := by exact_mod_cast small_pos _ _
  have hl : (0:ℝ) < Nat.lcmUpto (2*r) := by exact_mod_cast Nat.lcmUpto_pos _
  change log ((charge S x r * G^r : ℕ):ℝ) ≤ _
  rw [charge,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hsmall.ne' hl.ne',log_pow]
  unfold S at *
  norm_num only [Cheb39.rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_div,
    Rat.cast_ofNat] at hm hc hlog hg hu ⊢
  linarith only [hm,hc,hlog,hg,hu,hd,hp]

end Erdos699.Peaks.Eight.AP.Interval.Shift
