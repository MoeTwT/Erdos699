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

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 15689 17037 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 17037 18385 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 18385 19734 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 19734 21082 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 21082 22431 29459625035212 37 3600000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 15689 22431 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
