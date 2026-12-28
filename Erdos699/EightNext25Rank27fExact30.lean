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

private theorem win30_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 211194 212542 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win30_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 212542 213890 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win30_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 213890 215238 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win30_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 215238 216586 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win30_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 216586 217935 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows30 : Covered plus4 minus4 fees4 1 1 1 0 1 1 211194 217935 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win30_0)
      (Fast6.window_sound rates4 win30_1))
      (Packed.join
      (Fast6.window_sound rates4 win30_2)
      (Packed.join
      (Fast6.window_sound rates4 win30_3)
      (Fast6.window_sound rates4 win30_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
