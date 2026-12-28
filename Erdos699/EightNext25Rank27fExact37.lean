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

private theorem win37_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258385 259733 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win37_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 259733 261081 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win37_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261081 262429 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win37_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 262429 263777 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win37_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 263777 265126 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows37 : Covered plus4 minus4 fees4 1 1 1 0 1 1 258385 265126 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win37_0)
      (Fast6.window_sound rates4 win37_1))
      (Packed.join
      (Fast6.window_sound rates4 win37_2)
      (Packed.join
      (Fast6.window_sound rates4 win37_3)
      (Fast6.window_sound rates4 win37_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
