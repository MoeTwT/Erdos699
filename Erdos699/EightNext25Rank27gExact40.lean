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

private theorem win40_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 274781 276123 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win40_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 276123 277465 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win40_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 277465 278807 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win40_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 278807 280149 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win40_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 280149 281491 22078072664613 40 2560000 = true := by
  decide +kernel

theorem windows40 : Covered plus4 minus4 fees4 1 1 1 0 1 1 274781 281491 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win40_0)
      (Fast6.window_sound rates4 win40_1))
      (Packed.join
      (Fast6.window_sound rates4 win40_2)
      (Packed.join
      (Fast6.window_sound rates4 win40_3)
      (Fast6.window_sound rates4 win40_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
