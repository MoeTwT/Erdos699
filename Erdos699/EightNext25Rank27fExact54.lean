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

private theorem win54_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 372991 374339 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win54_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 374339 375687 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win54_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 375687 377035 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win54_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 377035 378383 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win54_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 378383 379732 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows54 : Covered plus4 minus4 fees4 1 1 1 0 1 1 372991 379732 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win54_0)
      (Fast6.window_sound rates4 win54_1))
      (Packed.join
      (Fast6.window_sound rates4 win54_2)
      (Packed.join
      (Fast6.window_sound rates4 win54_3)
      (Fast6.window_sound rates4 win54_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
