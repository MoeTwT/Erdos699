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

private theorem win23_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 168301 169652 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win23_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 169652 171003 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win23_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 171003 172354 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win23_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 172354 173705 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win23_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 173705 175056 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows23 : Covered plus4 minus4 fees4 1 1 1 0 1 1 168301 175056 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win23_0)
      (Fast6.window_sound rates4 win23_1))
      (Packed.join
      (Fast6.window_sound rates4 win23_2)
      (Packed.join
      (Fast6.window_sound rates4 win23_3)
      (Fast6.window_sound rates4 win23_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
