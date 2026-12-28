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

private theorem win21_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 150520 151868 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win21_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 151868 153216 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win21_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 153216 154564 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win21_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 154564 155912 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win21_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 155912 157261 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows21 : Covered plus4 minus4 fees4 1 1 1 0 1 1 150520 157261 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win21_0)
      (Fast6.window_sound rates4 win21_1))
      (Packed.join
      (Fast6.window_sound rates4 win21_2)
      (Packed.join
      (Fast6.window_sound rates4 win21_3)
      (Fast6.window_sound rates4 win21_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
