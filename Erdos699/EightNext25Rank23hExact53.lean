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

private theorem win53_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 370941 372292 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win53_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 372292 373643 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win53_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 373643 374994 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win53_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 374994 376345 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win53_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 376345 377696 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows53 : Covered plus4 minus4 fees4 1 1 1 0 1 1 370941 377696 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win53_0)
      (Fast6.window_sound rates4 win53_1))
      (Packed.join
      (Fast6.window_sound rates4 win53_2)
      (Packed.join
      (Fast6.window_sound rates4 win53_3)
      (Fast6.window_sound rates4 win53_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
