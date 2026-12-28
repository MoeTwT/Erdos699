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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 12944 14294 36917140067140 36 3586198 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 14294 15645 36917140067140 36 3586198 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 15645 16996 36917140067140 36 3586198 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 16996 18347 36917140067140 36 3586198 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 18347 19698 36917140067140 37 3586198 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 12944 19698 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
