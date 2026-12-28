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

private theorem win45_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 312317 313665 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win45_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 313665 315013 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win45_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 315013 316362 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win45_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 316362 317710 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win45_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 317710 319059 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows45 : Covered plus4 minus4 fees4 1 1 1 0 1 1 312317 319059 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win45_0)
      (Fast6.window_sound rates4 win45_1))
      (Packed.join
      (Fast6.window_sound rates4 win45_2)
      (Packed.join
      (Fast6.window_sound rates4 win45_3)
      (Fast6.window_sound rates4 win45_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
