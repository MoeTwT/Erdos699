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

private theorem win53_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 366249 367597 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win53_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 367597 368945 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win53_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 368945 370294 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win53_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 370294 371642 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win53_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 371642 372991 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows53 : Covered plus4 minus4 fees4 1 1 1 0 1 1 366249 372991 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win53_0)
      (Fast6.window_sound rates4 win53_1))
      (Packed.join
      (Fast6.window_sound rates4 win53_2)
      (Packed.join
      (Fast6.window_sound rates4 win53_3)
      (Fast6.window_sound rates4 win53_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
