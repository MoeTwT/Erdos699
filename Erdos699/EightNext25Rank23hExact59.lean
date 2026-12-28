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

private theorem win59_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 411469 412820 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win59_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 412820 414171 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win59_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 414171 415522 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win59_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 415522 416873 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win59_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 416873 418224 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows59 : Covered plus4 minus4 fees4 1 1 1 0 1 1 411469 418224 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win59_0)
      (Fast6.window_sound rates4 win59_1))
      (Packed.join
      (Fast6.window_sound rates4 win59_2)
      (Packed.join
      (Fast6.window_sound rates4 win59_3)
      (Fast6.window_sound rates4 win59_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
