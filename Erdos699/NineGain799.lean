module

public import Erdos699.NineTripleLower
import all Erdos699.FourteenGcd7_9_9

/-!
# A common factor for all three residual forms in direction (7, 9, 9)
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

theorem gain799 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (35*k) (45*k+s) (45*k) (2281285334^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=35) (y:=45) (z:=45) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

/-- Doubling the direction keeps the middle index even at every scale. -/
theorem gain799_twice {k s : ℕ} (hk : 20000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (70*k) (90*k+s) (90*k) ((2281285334^2)^k) A B D := by
  have h := gain799 (k:=2*k) (by omega) hs A B D
  rw [← pow_mul]
  rwa [show 35*(2*k) = 70*k by omega, show 45*(2*k) = 90*k by omega] at h

end Erdos699.Peaks.Fourteen.Factors
