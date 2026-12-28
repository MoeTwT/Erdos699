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

private theorem win36_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 251643 252991 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win36_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 252991 254339 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win36_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 254339 255688 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win36_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 255688 257036 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win36_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 257036 258385 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows36 : Covered plus4 minus4 fees4 1 1 1 0 1 1 251643 258385 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win36_0)
      (Fast6.window_sound rates4 win36_1))
      (Packed.join
      (Fast6.window_sound rates4 win36_2)
      (Packed.join
      (Fast6.window_sound rates4 win36_3)
      (Fast6.window_sound rates4 win36_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
