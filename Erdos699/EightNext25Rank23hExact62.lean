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

private theorem win62_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 431733 433084 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win62_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 433084 434435 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win62_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 434435 435786 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win62_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 435786 437137 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win62_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 437137 438488 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows62 : Covered plus4 minus4 fees4 1 1 1 0 1 1 431733 438488 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win62_0)
      (Fast6.window_sound rates4 win62_1))
      (Packed.join
      (Fast6.window_sound rates4 win62_2)
      (Packed.join
      (Fast6.window_sound rates4 win62_3)
      (Fast6.window_sound rates4 win62_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
