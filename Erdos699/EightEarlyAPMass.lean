module

public import Erdos699.EightEarlyAPMassBase

/-!
# Applying the factorial and prime-power bounds
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem pack_bound {k : ℕ} (hk : 77155 ≤ k) :
    1 + Real.log ((360*k:ℕ):ℝ) + k * Real.log ((7905791:ℕ):ℝ) ≤
      Real.log (pack (360*k) (doubleCarry (60*k) (120*k) (180*k))) := by
  exact Sharp.weighted_gain (f:=doubleCarry (60*k) (120*k) (180*k))
    (S:=360) (r:=k) (L:=7905791) Sharp.sharp Carry.upper hk (fun q hq => Carry.checked hq)

end Erdos699.Peaks.Eight.AP.Interval
