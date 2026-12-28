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

private theorem win40_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 283130 284481 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win40_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 284481 285832 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win40_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 285832 287183 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win40_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 287183 288534 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win40_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 288534 289885 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows40 : Covered plus4 minus4 fees4 1 1 1 0 1 1 283130 289885 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win40_0)
      (Fast6.window_sound rates4 win40_1))
      (Packed.join
      (Fast6.window_sound rates4 win40_2)
      (Packed.join
      (Fast6.window_sound rates4 win40_3)
      (Fast6.window_sound rates4 win40_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
