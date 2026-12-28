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

private theorem win54_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 377696 379046 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win54_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 379046 380397 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win54_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 380397 381748 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win54_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 381748 383099 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win54_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 383099 384450 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows54 : Covered plus4 minus4 fees4 1 1 1 0 1 1 377696 384450 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win54_0)
      (Fast6.window_sound rates4 win54_1))
      (Packed.join
      (Fast6.window_sound rates4 win54_2)
      (Packed.join
      (Fast6.window_sound rates4 win54_3)
      (Fast6.window_sound rates4 win54_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
