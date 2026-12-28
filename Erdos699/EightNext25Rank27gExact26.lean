module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win26_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 180836 182178 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win26_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 182178 183520 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win26_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 183520 184862 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win26_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 184862 186204 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win26_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 186204 187546 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows26 : Covered plus4 minus4 fees4 1 1 1 0 1 1 180836 187546 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win26_0)
      (Fast6.window_sound rates4 win26_1))
      (Packed.join
      (Fast6.window_sound rates4 win26_2)
      (Packed.join
      (Fast6.window_sound rates4 win26_3)
      (Fast6.window_sound rates4 win26_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
