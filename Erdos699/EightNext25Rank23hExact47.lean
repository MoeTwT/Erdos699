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

private theorem win47_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 330413 331764 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win47_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 331764 333115 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win47_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 333115 334466 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win47_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 334466 335817 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win47_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 335817 337168 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows47 : Covered plus4 minus4 fees4 1 1 1 0 1 1 330413 337168 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win47_0)
      (Fast6.window_sound rates4 win47_1))
      (Packed.join
      (Fast6.window_sound rates4 win47_2)
      (Packed.join
      (Fast6.window_sound rates4 win47_3)
      (Fast6.window_sound rates4 win47_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
