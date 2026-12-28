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

private theorem win60_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 418224 419574 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win60_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 419574 420925 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win60_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 420925 422276 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win60_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 422276 423627 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win60_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 423627 424978 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows60 : Covered plus4 minus4 fees4 1 1 1 0 1 1 418224 424978 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win60_0)
      (Fast6.window_sound rates4 win60_1))
      (Packed.join
      (Fast6.window_sound rates4 win60_2)
      (Packed.join
      (Fast6.window_sound rates4 win60_3)
      (Fast6.window_sound rates4 win60_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
