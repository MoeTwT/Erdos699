module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win35_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 249357 250708 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win35_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 250708 252059 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win35_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 252059 253410 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win35_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 253410 254761 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win35_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 254761 256112 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows35 : Covered plus4 minus4 fees4 1 1 1 0 1 1 249357 256112 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win35_0)
      (Fast6.window_sound rates4 win35_1))
      (Packed.join
      (Fast6.window_sound rates4 win35_2)
      (Packed.join
      (Fast6.window_sound rates4 win35_3)
      (Fast6.window_sound rates4 win35_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
