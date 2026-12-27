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

private theorem win17_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119780 121132 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win17_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 121132 122485 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win17_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 122485 123838 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win17_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 123838 125191 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win17_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 125191 126544 16182497442575 38 1176000 = true := by
  decide +kernel

theorem windows17 : Covered plus4 minus4 fees4 1 1 1 0 1 1 119780 126544 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win17_0)
      (Fast6.window_sound rates4 win17_1))
      (Packed.join
      (Fast6.window_sound rates4 win17_2)
      (Packed.join
      (Fast6.window_sound rates4 win17_3)
      (Fast6.window_sound rates4 win17_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
