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

private theorem win28_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 202074 203425 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win28_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 203425 204776 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win28_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 204776 206127 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win28_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 206127 207478 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win28_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 207478 208829 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows28 : Covered plus4 minus4 fees4 1 1 1 0 1 1 202074 208829 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win28_0)
      (Fast6.window_sound rates4 win28_1))
      (Packed.join
      (Fast6.window_sound rates4 win28_2)
      (Packed.join
      (Fast6.window_sound rates4 win28_3)
      (Fast6.window_sound rates4 win28_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
