module

public import Erdos699.EightNext25Rank25cWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 72996 74577 30128874079243 37 1176000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 74577 76159 30128874079243 37 1176000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 76159 77741 30128874079243 37 1176000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 77741 79323 30128874079243 37 1176000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 72996 79323 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Fast6.window_sound rates4 win9_1))
      (Packed.join
      (Fast6.window_sound rates4 win9_2)
      (Fast6.window_sound rates4 win9_3)))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
