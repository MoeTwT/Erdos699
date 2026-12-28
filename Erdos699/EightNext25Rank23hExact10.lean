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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 80490 81841 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 81841 83192 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 83192 84543 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 84543 85894 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 85894 87245 36917140067140 39 3586198 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 80490 87245 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Fast6.window_sound rates4 win10_1))
      (Packed.join
      (Fast6.window_sound rates4 win10_2)
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Fast6.window_sound rates4 win10_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
