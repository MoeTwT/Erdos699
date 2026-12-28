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

private theorem win52_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 364186 365537 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win52_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 365537 366888 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win52_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 366888 368239 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win52_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 368239 369590 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win52_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 369590 370941 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows52 : Covered plus4 minus4 fees4 1 1 1 0 1 1 364186 370941 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win52_0)
      (Fast6.window_sound rates4 win52_1))
      (Packed.join
      (Fast6.window_sound rates4 win52_2)
      (Packed.join
      (Fast6.window_sound rates4 win52_3)
      (Fast6.window_sound rates4 win52_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
