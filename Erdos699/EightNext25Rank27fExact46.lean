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

private theorem win46_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 319059 320407 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win46_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 320407 321755 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win46_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 321755 323103 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win46_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 323103 324451 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win46_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 324451 325800 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows46 : Covered plus4 minus4 fees4 1 1 1 0 1 1 319059 325800 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win46_0)
      (Fast6.window_sound rates4 win46_1))
      (Packed.join
      (Fast6.window_sound rates4 win46_2)
      (Packed.join
      (Fast6.window_sound rates4 win46_3)
      (Fast6.window_sound rates4 win46_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
