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

private theorem win19_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 141282 142633 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win19_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 142633 143984 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win19_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 143984 145335 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win19_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 145335 146686 36917140067140 39 3586198 = true := by
  decide +kernel

private theorem win19_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 146686 148037 36917140067140 39 3586198 = true := by
  decide +kernel

theorem windows19 : Covered plus4 minus4 fees4 1 1 1 0 1 1 141282 148037 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win19_0)
      (Fast6.window_sound rates4 win19_1))
      (Packed.join
      (Fast6.window_sound rates4 win19_2)
      (Packed.join
      (Fast6.window_sound rates4 win19_3)
      (Fast6.window_sound rates4 win19_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
