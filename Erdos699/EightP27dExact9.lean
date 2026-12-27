module

public import Erdos699.EightP27dWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 65670 67022 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 67022 68375 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 68375 69728 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69728 71081 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 71081 72434 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 65670 72434 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Fast6.window_sound rates4 win9_1))
      (Packed.join
      (Fast6.window_sound rates4 win9_2)
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Fast6.window_sound rates4 win9_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
