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

private theorem win56_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 391205 392556 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win56_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 392556 393907 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win56_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 393907 395258 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win56_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 395258 396609 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win56_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 396609 397960 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows56 : Covered plus4 minus4 fees4 1 1 1 0 1 1 391205 397960 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win56_0)
      (Fast6.window_sound rates4 win56_1))
      (Packed.join
      (Fast6.window_sound rates4 win56_2)
      (Packed.join
      (Fast6.window_sound rates4 win56_3)
      (Fast6.window_sound rates4 win56_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
