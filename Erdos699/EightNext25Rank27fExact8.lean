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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 62880 64228 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 64228 65576 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 65576 66924 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 66924 68272 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 68272 69621 29459625035212 38 3600000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 62880 69621 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Fast6.window_sound rates4 win8_1))
      (Packed.join
      (Fast6.window_sound rates4 win8_2)
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Fast6.window_sound rates4 win8_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
