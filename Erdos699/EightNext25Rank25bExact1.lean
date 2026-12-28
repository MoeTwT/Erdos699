module

public import Erdos699.EightNext25Rank25bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45038 46369 45119716977021 36 1176000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 46369 47701 45119716977021 36 1176000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 47701 49032 45119716977021 36 1176000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 49032 50364 45119716977021 36 1176000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 50364 51696 45119716977021 36 1176000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 45038 51696 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
