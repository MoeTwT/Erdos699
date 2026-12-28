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

private theorem win55_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 384450 385801 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win55_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 385801 387152 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win55_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 387152 388503 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win55_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 388503 389854 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win55_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 389854 391205 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows55 : Covered plus4 minus4 fees4 1 1 1 0 1 1 384450 391205 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win55_0)
      (Fast6.window_sound rates4 win55_1))
      (Packed.join
      (Fast6.window_sound rates4 win55_2)
      (Packed.join
      (Fast6.window_sound rates4 win55_3)
      (Fast6.window_sound rates4 win55_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
