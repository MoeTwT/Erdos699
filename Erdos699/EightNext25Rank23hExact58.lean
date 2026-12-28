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

private theorem win58_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 404714 406065 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win58_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 406065 407416 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win58_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 407416 408767 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win58_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 408767 410118 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win58_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 410118 411469 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows58 : Covered plus4 minus4 fees4 1 1 1 0 1 1 404714 411469 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win58_0)
      (Fast6.window_sound rates4 win58_1))
      (Packed.join
      (Fast6.window_sound rates4 win58_2)
      (Packed.join
      (Fast6.window_sound rates4 win58_3)
      (Fast6.window_sound rates4 win58_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
