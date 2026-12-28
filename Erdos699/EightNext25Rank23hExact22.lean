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

private theorem win22_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 161546 162897 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win22_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 162897 164248 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win22_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 164248 165599 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win22_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 165599 166950 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win22_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 166950 168301 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows22 : Covered plus4 minus4 fees4 1 1 1 0 1 1 161546 168301 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win22_0)
      (Fast6.window_sound rates4 win22_1))
      (Packed.join
      (Fast6.window_sound rates4 win22_2)
      (Packed.join
      (Fast6.window_sound rates4 win22_3)
      (Fast6.window_sound rates4 win22_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
