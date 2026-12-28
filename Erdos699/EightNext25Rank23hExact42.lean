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

private theorem win42_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 296640 297990 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win42_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 297990 299341 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win42_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 299341 300692 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win42_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 300692 302043 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win42_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 302043 303394 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows42 : Covered plus4 minus4 fees4 1 1 1 0 1 1 296640 303394 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win42_0)
      (Fast6.window_sound rates4 win42_1))
      (Packed.join
      (Fast6.window_sound rates4 win42_2)
      (Packed.join
      (Fast6.window_sound rates4 win42_3)
      (Fast6.window_sound rates4 win42_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
