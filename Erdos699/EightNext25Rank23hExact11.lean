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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 87245 88596 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 88596 89947 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 89947 91298 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 91298 92649 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 92649 94000 36917140067140 39 3586198 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 87245 94000 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Fast6.window_sound rates4 win11_1))
      (Packed.join
      (Fast6.window_sound rates4 win11_2)
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Fast6.window_sound rates4 win11_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
