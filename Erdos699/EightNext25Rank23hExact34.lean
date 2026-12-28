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

private theorem win34_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242602 243953 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win34_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 243953 245304 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win34_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 245304 246655 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win34_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 246655 248006 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win34_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 248006 249357 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows34 : Covered plus4 minus4 fees4 1 1 1 0 1 1 242602 249357 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win34_0)
      (Fast6.window_sound rates4 win34_1))
      (Packed.join
      (Fast6.window_sound rates4 win34_2)
      (Packed.join
      (Fast6.window_sound rates4 win34_3)
      (Fast6.window_sound rates4 win34_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
