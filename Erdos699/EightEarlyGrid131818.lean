module

public import Erdos699.NineTripleLower
import all Erdos699.NineGcd13_18_18

/-!
# A common divisor for the three forms in direction (13, 18, 18)
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

theorem grid131818 {k s : ℕ} (hk : 57142 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (39*k) (54*k+s) (54*k) (292456178154^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=39) (y:=54) (z:=54) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
