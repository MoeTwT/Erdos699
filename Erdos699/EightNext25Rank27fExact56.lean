module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win56_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 386474 387822 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win56_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 387822 389170 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win56_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 389170 390519 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win56_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 390519 391867 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win56_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 391867 393216 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows56 : Covered plus4 minus4 fees4 1 1 1 0 1 1 386474 393216 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win56_0)
      (Fast6.window_sound rates4 win56_1))
      (Packed.join
      (Fast6.window_sound rates4 win56_2)
      (Packed.join
      (Fast6.window_sound rates4 win56_3)
      (Fast6.window_sound rates4 win56_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
