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

private theorem win39_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 276376 277726 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win39_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 277726 279077 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win39_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 279077 280428 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win39_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 280428 281779 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win39_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 281779 283130 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows39 : Covered plus4 minus4 fees4 1 1 1 0 1 1 276376 283130 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win39_0)
      (Fast6.window_sound rates4 win39_1))
      (Packed.join
      (Fast6.window_sound rates4 win39_2)
      (Packed.join
      (Fast6.window_sound rates4 win39_3)
      (Fast6.window_sound rates4 win39_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
