module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win44_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 305575 306923 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win44_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 306923 308271 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win44_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 308271 309620 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win44_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 309620 310968 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win44_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 310968 312317 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows44 : Covered plus4 minus4 fees4 1 1 1 0 1 1 305575 312317 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win44_0)
      (Fast6.window_sound rates4 win44_1))
      (Packed.join
      (Fast6.window_sound rates4 win44_2)
      (Packed.join
      (Fast6.window_sound rates4 win44_3)
      (Fast6.window_sound rates4 win44_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
