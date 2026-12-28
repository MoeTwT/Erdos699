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

private theorem win30_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 215584 216934 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win30_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 216934 218285 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win30_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 218285 219636 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win30_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 219636 220987 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win30_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 220987 222338 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows30 : Covered plus4 minus4 fees4 1 1 1 0 1 1 215584 222338 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win30_0)
      (Fast6.window_sound rates4 win30_1))
      (Packed.join
      (Fast6.window_sound rates4 win30_2)
      (Packed.join
      (Fast6.window_sound rates4 win30_3)
      (Fast6.window_sound rates4 win30_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
