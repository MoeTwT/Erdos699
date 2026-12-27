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

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 73635 74967 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 74967 76300 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 76300 77633 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 77633 78966 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 78966 80299 29558127334125 37 1176000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 73635 80299 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Fast6.window_sound rates4 win9_1))
      (Packed.join
      (Fast6.window_sound rates4 win9_2)
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Fast6.window_sound rates4 win9_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
