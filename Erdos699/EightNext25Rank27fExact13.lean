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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 96588 97936 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 97936 99284 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 99284 100632 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 100632 101980 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 101980 103329 29459625035212 39 3600000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 96588 103329 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Fast6.window_sound rates4 win13_1))
      (Packed.join
      (Fast6.window_sound rates4 win13_2)
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Fast6.window_sound rates4 win13_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
