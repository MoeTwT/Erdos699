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

private theorem win28_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 194257 195599 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win28_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 195599 196941 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win28_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 196941 198283 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win28_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 198283 199625 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win28_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 199625 200967 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows28 : Covered plus4 minus4 fees4 1 1 1 0 1 1 194257 200967 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win28_0)
      (Fast6.window_sound rates4 win28_1))
      (Packed.join
      (Fast6.window_sound rates4 win28_2)
      (Packed.join
      (Fast6.window_sound rates4 win28_3)
      (Fast6.window_sound rates4 win28_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
