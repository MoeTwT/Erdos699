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

private theorem win17_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 123554 124902 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win17_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 124902 126250 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win17_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 126250 127598 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win17_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127598 128946 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win17_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 128946 130295 29459625035212 39 3600000 = true := by
  decide +kernel

theorem windows17 : Covered plus4 minus4 fees4 1 1 1 0 1 1 123554 130295 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win17_0)
      (Fast6.window_sound rates4 win17_1))
      (Packed.join
      (Fast6.window_sound rates4 win17_2)
      (Packed.join
      (Fast6.window_sound rates4 win17_3)
      (Fast6.window_sound rates4 win17_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
