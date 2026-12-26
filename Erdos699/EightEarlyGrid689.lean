module

public import Erdos699.NineTripleLower
import all Erdos699.NineGcd6_8_9

/-!
# A common divisor for the three forms in direction (6, 8, 9)
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

theorem grid689 {k s : ℕ} (hk : 43478 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (30*k) (40*k+s) (45*k) (2549420^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=30) (y:=40) (z:=45) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
