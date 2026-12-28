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

private theorem win38_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261360 262702 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win38_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 262702 264044 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win38_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 264044 265386 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win38_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 265386 266728 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win38_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 266728 268070 22078072664613 40 2560000 = true := by
  decide +kernel

theorem windows38 : Covered plus4 minus4 fees4 1 1 1 0 1 1 261360 268070 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win38_0)
      (Fast6.window_sound rates4 win38_1))
      (Packed.join
      (Fast6.window_sound rates4 win38_2)
      (Packed.join
      (Fast6.window_sound rates4 win38_3)
      (Fast6.window_sound rates4 win38_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
