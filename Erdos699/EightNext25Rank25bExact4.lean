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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 65012 66343 45119716977021 37 1176000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 66343 67675 45119716977021 37 1176000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 67675 69007 45119716977021 37 1176000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69007 70339 45119716977021 37 1176000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 70339 71671 45119716977021 37 1176000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 65012 71671 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Fast6.window_sound rates4 win4_1))
      (Packed.join
      (Fast6.window_sound rates4 win4_2)
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Fast6.window_sound rates4 win4_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
