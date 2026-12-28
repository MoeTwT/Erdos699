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

private theorem win47_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 325800 327148 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win47_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 327148 328496 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win47_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 328496 329845 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win47_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 329845 331193 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win47_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 331193 332542 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows47 : Covered plus4 minus4 fees4 1 1 1 0 1 1 325800 332542 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win47_0)
      (Fast6.window_sound rates4 win47_1))
      (Packed.join
      (Fast6.window_sound rates4 win47_2)
      (Packed.join
      (Fast6.window_sound rates4 win47_3)
      (Fast6.window_sound rates4 win47_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
