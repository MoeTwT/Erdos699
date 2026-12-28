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

private theorem win33_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 235848 237198 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win33_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 237198 238549 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win33_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 238549 239900 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win33_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239900 241251 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win33_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 241251 242602 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows33 : Covered plus4 minus4 fees4 1 1 1 0 1 1 235848 242602 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win33_0)
      (Fast6.window_sound rates4 win33_1))
      (Packed.join
      (Fast6.window_sound rates4 win33_2)
      (Packed.join
      (Fast6.window_sound rates4 win33_3)
      (Fast6.window_sound rates4 win33_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
