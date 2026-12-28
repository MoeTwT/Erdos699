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

private theorem win29_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 208829 210180 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win29_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 210180 211531 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win29_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 211531 212882 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win29_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 212882 214233 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win29_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 214233 215584 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows29 : Covered plus4 minus4 fees4 1 1 1 0 1 1 208829 215584 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win29_0)
      (Fast6.window_sound rates4 win29_1))
      (Packed.join
      (Fast6.window_sound rates4 win29_2)
      (Packed.join
      (Fast6.window_sound rates4 win29_3)
      (Fast6.window_sound rates4 win29_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
