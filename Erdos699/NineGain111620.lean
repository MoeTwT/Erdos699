module

public import Erdos699.NineTripleLower
import all Erdos699.FourteenGcd11_16_20

/-!
# A common factor for all three residual forms in direction (11, 16, 20)
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

theorem gain111620 {k s : ℕ} (hk : 35460 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (33*k) (48*k+s) (60*k) (1350636^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=33) (y:=48) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
