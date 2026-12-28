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

private theorem win63_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 438488 439838 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win63_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 439838 441189 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win63_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 441189 442540 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win63_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 442540 443891 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win63_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 443891 445242 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows63 : Covered plus4 minus4 fees4 1 1 1 0 1 1 438488 445242 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win63_0)
      (Fast6.window_sound rates4 win63_1))
      (Packed.join
      (Fast6.window_sound rates4 win63_2)
      (Packed.join
      (Fast6.window_sound rates4 win63_3)
      (Fast6.window_sound rates4 win63_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
