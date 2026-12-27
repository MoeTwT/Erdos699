module

public import Erdos699.EightP23bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win18_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 133608 134940 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win18_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 134940 136273 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win18_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 136273 137606 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win18_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 137606 138939 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win18_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 138939 140272 29558127334125 38 1176000 = true := by
  decide +kernel

theorem windows18 : Covered plus4 minus4 fees4 1 1 1 0 1 1 133608 140272 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win18_0)
      (Fast6.window_sound rates4 win18_1))
      (Packed.join
      (Fast6.window_sound rates4 win18_2)
      (Packed.join
      (Fast6.window_sound rates4 win18_3)
      (Fast6.window_sound rates4 win18_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
