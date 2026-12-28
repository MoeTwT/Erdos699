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

private theorem win48_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 337168 338518 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win48_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 338518 339869 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win48_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 339869 341220 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win48_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 341220 342571 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win48_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 342571 343922 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows48 : Covered plus4 minus4 fees4 1 1 1 0 1 1 337168 343922 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win48_0)
      (Fast6.window_sound rates4 win48_1))
      (Packed.join
      (Fast6.window_sound rates4 win48_2)
      (Packed.join
      (Fast6.window_sound rates4 win48_3)
      (Fast6.window_sound rates4 win48_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
