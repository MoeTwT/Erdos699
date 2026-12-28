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

private theorem win52_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 359508 360856 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win52_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 360856 362204 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win52_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 362204 363552 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win52_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 363552 364900 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win52_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 364900 366249 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows52 : Covered plus4 minus4 fees4 1 1 1 0 1 1 359508 366249 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win52_0)
      (Fast6.window_sound rates4 win52_1))
      (Packed.join
      (Fast6.window_sound rates4 win52_2)
      (Packed.join
      (Fast6.window_sound rates4 win52_3)
      (Fast6.window_sound rates4 win52_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
