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

private theorem win15_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 114264 115614 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win15_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 115614 116965 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win15_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 116965 118316 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win15_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 118316 119667 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win15_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 119667 121018 36917140067140 39 3586198 = true := by
  decide +kernel

theorem windows15 : Covered plus4 minus4 fees4 1 1 1 0 1 1 114264 121018 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win15_0)
      (Fast6.window_sound rates4 win15_1))
      (Packed.join
      (Fast6.window_sound rates4 win15_2)
      (Packed.join
      (Fast6.window_sound rates4 win15_3)
      (Fast6.window_sound rates4 win15_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
