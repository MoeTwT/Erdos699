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

private theorem win15_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 106253 107605 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win15_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 107605 108958 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win15_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 108958 110311 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win15_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 110311 111664 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win15_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 111664 113017 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows15 : Covered plus4 minus4 fees4 1 1 1 0 1 1 106253 113017 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win15_0)
      (Fast6.window_sound rates4 win15_1))
      (Packed.join
      (Fast6.window_sound rates4 win15_2)
      (Packed.join
      (Fast6.window_sound rates4 win15_3)
      (Fast6.window_sound rates4 win15_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
