module

public import Erdos699.EightNext25Rank25aWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win18_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 140692 142044 30213750971342 38 1176000 = true := by
  decide +kernel

private theorem win18_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 142044 143397 30213750971342 38 1176000 = true := by
  decide +kernel

private theorem win18_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143397 144750 30213750971342 38 1176000 = true := by
  decide +kernel

private theorem win18_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 144750 146103 30213750971342 38 1176000 = true := by
  decide +kernel

private theorem win18_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146103 147456 30213750971342 38 1176000 = true := by
  decide +kernel

theorem windows18 : Covered plus4 minus4 fees4 1 1 1 0 1 1 140692 147456 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win18_0)
      (Fast6.window_sound rates4 win18_1))
      (Packed.join
      (Fast6.window_sound rates4 win18_2)
      (Packed.join
      (Fast6.window_sound rates4 win18_3)
      (Fast6.window_sound rates4 win18_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
