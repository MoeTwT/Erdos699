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

private theorem win44_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 310149 311500 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win44_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 311500 312851 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win44_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 312851 314202 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win44_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 314202 315553 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win44_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 315553 316904 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows44 : Covered plus4 minus4 fees4 1 1 1 0 1 1 310149 316904 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win44_0)
      (Fast6.window_sound rates4 win44_1))
      (Packed.join
      (Fast6.window_sound rates4 win44_2)
      (Packed.join
      (Fast6.window_sound rates4 win44_3)
      (Fast6.window_sound rates4 win44_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
