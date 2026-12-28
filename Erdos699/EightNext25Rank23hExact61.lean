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

private theorem win61_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 424978 426329 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win61_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 426329 427680 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win61_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 427680 429031 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win61_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 429031 430382 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win61_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 430382 431733 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows61 : Covered plus4 minus4 fees4 1 1 1 0 1 1 424978 431733 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win61_0)
      (Fast6.window_sound rates4 win61_1))
      (Packed.join
      (Fast6.window_sound rates4 win61_2)
      (Packed.join
      (Fast6.window_sound rates4 win61_3)
      (Fast6.window_sound rates4 win61_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
