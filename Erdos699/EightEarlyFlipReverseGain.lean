module

public import Erdos699.EightEarlyAPPack
public import Erdos699.EightEarlyFlipReverseResidue

/-!
# A reduced cost for the small prime powers in a reverse carry estimate
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Analytic Real
set_option Elab.async false
set_option maxHeartbeats 1600000

def Bound (x y z G : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 2*(x+y+z) ≤ 360 ∧ 0 < G ∧
  ∃ L : ℕ, 2*G ≤ L ∧ ∀ r : ℕ, 75500 ≤ r →
    1 + log ((2*(x+y+z)*r:ℕ):ℝ) + r * log L ≤
      log (pack (2*(x+y+z)*r) (reverse (x*r) (y*r) (z*r)))

private theorem comparison {G L : ℕ} (hG : 0 < G) (hl : 2*G ≤ L) :
    log 2 + log (G:ℝ) ≤ log L := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast hl)

def charge (S x r : ℕ) := small (S*r) 1080 * Nat.lcmUpto (r/3+1) * (x*r+1)

theorem charge_pos (S x r : ℕ) : 0 < charge S x r :=
  Nat.mul_pos (Nat.mul_pos (small_pos _ _) (Nat.lcmUpto_pos _)) (by omega)

theorem gain {x y z G r : ℕ} (hb : Bound x y z G) (hr : 75500 ≤ r) :
    charge (2*(x+y+z)) x r * G^r ≤ pack (2*(x+y+z)*r) (reverse (x*r) (y*r) (z*r)) := by
  obtain ⟨hx,hy,hz,hS,hG,L,hL,hb⟩ := hb
  let S := 2*(x+y+z)
  have hs : 0 < S := by unfold S;omega
  have hr0 : 0 < r := by omega
  have hN : 0 < S*r := Nat.mul_pos hs hr0
  have hv : x*r+1 ≤ S*r :=
    (Nat.mul_lt_mul_of_pos_right (by unfold S;omega : x < S) hr0)
  have hlog := log_budget S 75500 r 27 hs (by decide) hr (by unfold S;omega)
  have hm := log_le_log (show 0 < (small (S*r) 1080:ℝ) by exact_mod_cast small_pos _ _)
    (show (small (S*r) 1080:ℝ) ≤ ((S*r:ℕ):ℝ)^(1080+1) by exact_mod_cast small_le hN 1080)
  rw [log_pow] at hm
  have hc := Cheb39.lcm_sharp (r/3+1)
  have hstep : 100*((r/3+1:ℕ):ℝ) ≤ 34*(r:ℝ) := by
    exact_mod_cast (show 100*(r/3+1) ≤ 34*r by omega)
  have hstep' := mul_le_mul_of_nonneg_right hstep (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hu := log_le_log (show 0 < ((x*r+1:ℕ):ℝ) by positivity)
    (show ((x*r+1:ℕ):ℝ) ≤ ((S*r:ℕ):ℝ) by exact_mod_cast hv)
  have hg := hb r hr
  have hd := mul_le_mul_of_nonneg_left (comparison hG hL) (Nat.cast_nonneg (α:=ℝ) r)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (log_le_log_iff (by exact_mod_cast Nat.mul_pos (charge_pos S x r) (Nat.pow_pos hG))
    (by exact_mod_cast pack_pos _ _)).mp
  have hsmall : (0:ℝ) < small (S*r) 1080 := by exact_mod_cast small_pos _ _
  have hl : (0:ℝ) < Nat.lcmUpto (r/3+1) := by exact_mod_cast Nat.lcmUpto_pos _
  change log ((charge S x r * G^r : ℕ):ℝ) ≤ _
  rw [charge,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hsmall.ne' hl.ne',log_pow]
  unfold S at *
  norm_num only [Cheb39.rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_div,
    Rat.cast_ofNat] at hm hc hlog hg hu hstep' ⊢
  linarith only [hm,hc,hlog,hg,hu,hd,hp,hstep']

end Erdos699.Peaks.Eight.AP.Interval.Reverse
