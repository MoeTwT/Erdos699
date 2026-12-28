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

private theorem win45_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 316904 318254 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win45_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 318254 319605 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win45_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 319605 320956 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win45_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 320956 322307 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win45_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 322307 323658 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows45 : Covered plus4 minus4 fees4 1 1 1 0 1 1 316904 323658 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win45_0)
      (Fast6.window_sound rates4 win45_1))
      (Packed.join
      (Fast6.window_sound rates4 win45_2)
      (Packed.join
      (Fast6.window_sound rates4 win45_3)
      (Fast6.window_sound rates4 win45_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
