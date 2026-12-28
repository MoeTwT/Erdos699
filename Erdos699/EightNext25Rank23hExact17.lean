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

private theorem win17_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127773 129124 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win17_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 129124 130475 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win17_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 130475 131826 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win17_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131826 133177 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win17_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133177 134528 36917140067140 39 3586198 = true := by
  decide +kernel

theorem windows17 : Covered plus4 minus4 fees4 1 1 1 0 1 1 127773 134528 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win17_0)
      (Fast6.window_sound rates4 win17_1))
      (Packed.join
      (Fast6.window_sound rates4 win17_2)
      (Packed.join
      (Fast6.window_sound rates4 win17_3)
      (Fast6.window_sound rates4 win17_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
