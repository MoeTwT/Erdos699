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

private theorem win57_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 397960 399310 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win57_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 399310 400661 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win57_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 400661 402012 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win57_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 402012 403363 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win57_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 403363 404714 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows57 : Covered plus4 minus4 fees4 1 1 1 0 1 1 397960 404714 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win57_0)
      (Fast6.window_sound rates4 win57_1))
      (Packed.join
      (Fast6.window_sound rates4 win57_2)
      (Packed.join
      (Fast6.window_sound rates4 win57_3)
      (Fast6.window_sound rates4 win57_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
