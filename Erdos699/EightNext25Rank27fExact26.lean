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

private theorem win26_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 184228 185576 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win26_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 185576 186924 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win26_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 186924 188272 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win26_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 188272 189620 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win26_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 189620 190969 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows26 : Covered plus4 minus4 fees4 1 1 1 0 1 1 184228 190969 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win26_0)
      (Fast6.window_sound rates4 win26_1))
      (Packed.join
      (Fast6.window_sound rates4 win26_2)
      (Packed.join
      (Fast6.window_sound rates4 win26_3)
      (Fast6.window_sound rates4 win26_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
