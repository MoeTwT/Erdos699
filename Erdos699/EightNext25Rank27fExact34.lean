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

private theorem win34_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 238160 239508 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win34_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239508 240856 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win34_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 240856 242205 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win34_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242205 243553 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win34_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 243553 244902 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows34 : Covered plus4 minus4 fees4 1 1 1 0 1 1 238160 244902 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win34_0)
      (Fast6.window_sound rates4 win34_1))
      (Packed.join
      (Fast6.window_sound rates4 win34_2)
      (Packed.join
      (Fast6.window_sound rates4 win34_3)
      (Fast6.window_sound rates4 win34_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
