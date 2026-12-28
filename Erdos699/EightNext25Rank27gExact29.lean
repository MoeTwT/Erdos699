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

private theorem win29_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 200967 202309 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win29_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 202309 203651 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win29_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 203651 204993 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win29_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 204993 206335 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win29_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 206335 207677 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows29 : Covered plus4 minus4 fees4 1 1 1 0 1 1 200967 207677 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win29_0)
      (Fast6.window_sound rates4 win29_1))
      (Packed.join
      (Fast6.window_sound rates4 win29_2)
      (Packed.join
      (Fast6.window_sound rates4 win29_3)
      (Fast6.window_sound rates4 win29_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
