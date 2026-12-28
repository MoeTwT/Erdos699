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

private theorem win40_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 278609 279957 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win40_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 279957 281305 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win40_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 281305 282654 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win40_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 282654 284002 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win40_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 284002 285351 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows40 : Covered plus4 minus4 fees4 1 1 1 0 1 1 278609 285351 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win40_0)
      (Fast6.window_sound rates4 win40_1))
      (Packed.join
      (Fast6.window_sound rates4 win40_2)
      (Packed.join
      (Fast6.window_sound rates4 win40_3)
      (Fast6.window_sound rates4 win40_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
