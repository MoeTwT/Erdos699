module

public import Erdos699.SevenPowBits
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed logarithm bounds at rational arguments

Two outward roundings at 28 successive squarings bound log to base 2.
Multiplying the bounds for the numerator and the denominator separately
keeps the direction valid even for arguments below one.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Arch
open Real Erdos699.Seven

set_option Elab.async false
set_option exponentiation.threshold 300000000
set_option maxHeartbeats 1600000

def logTest (x y : ℕ) (lo hi : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ Bits.valid x ∧ Bits.valid y ∧
    lo * 268435456 * 1000000000 ≤
      ((Bits.lo x:ℤ) * 693147180 - (Bits.hi y:ℤ) * 693147181) * 100000000 ∧
    ((Bits.hi x:ℤ) * 693147181 - (Bits.lo y:ℤ) * 693147180) * 100000000 ≤
      hi * 268435456 * 1000000000

instance (x y : ℕ) (lo hi : ℤ) : Decidable (logTest x y lo hi) := by
  unfold logTest
  infer_instance

private theorem bounds {n : ℕ} (hn : 0 < n) (hv : Bits.valid n) :
    (Bits.lo n:ℝ) * 693147180 ≤ 268435456 * 1000000000 * log n ∧
    268435456 * 1000000000 * log n ≤ (Bits.hi n:ℝ) * 693147181 := by
  have hl := log_le_log (by positivity : (0:ℝ) < 2^(Bits.lo n))
    (show (2:ℝ)^(Bits.lo n) ≤ (n:ℝ)^(2^28:ℕ) by exact_mod_cast Bits.lower hv)
  have hu := log_le_log (by positivity : (0:ℝ) < (n:ℝ)^(2^28:ℕ))
    (show (n:ℝ)^(2^28:ℕ) ≤ (2:ℝ)^(Bits.hi n) by exact_mod_cast Bits.upper n)
  rw [log_pow,log_pow] at hl hu
  norm_num1 at hl hu
  constructor
  · have h := Nat.cast_nonneg (α:=ℝ) (Bits.lo n)
    linarith only [hl, h, mul_le_mul_of_nonneg_left log_two_gt_d9.le h]
  · have h := Nat.cast_nonneg (α:=ℝ) (Bits.hi n)
    linarith only [hu, h, mul_le_mul_of_nonneg_left log_two_lt_d9.le h]

theorem log_bounds {x y : ℕ} {lo hi : ℤ} (h : logTest x y lo hi) :
    (lo:ℝ)/100000000 ≤ log ((x:ℝ)/y) ∧ log ((x:ℝ)/y) ≤ (hi:ℝ)/100000000 := by
  obtain ⟨hx,hy,hx',hy',hl,hu⟩ := h
  have hl' := (Int.cast_le (R:=ℝ)).mpr hl
  have hu' := (Int.cast_le (R:=ℝ)).mpr hu
  push_cast at hl' hu'
  obtain ⟨hx₁,hx₂⟩ := bounds hx hx'
  obtain ⟨hy₁,hy₂⟩ := bounds hy hy'
  rw [log_div (by positivity) (by positivity)]
  constructor
  · linarith only [hl',hx₁,hy₂]
  · linarith only [hu',hx₂,hy₁]

end Erdos699.Peaks.Eight.FourPoint.Arch
