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

private theorem win16_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 116812 118160 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win16_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 118160 119508 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win16_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 119508 120857 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win16_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 120857 122205 29459625035212 39 3600000 = true := by
  decide +kernel

private theorem win16_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 122205 123554 29459625035212 39 3600000 = true := by
  decide +kernel

theorem windows16 : Covered plus4 minus4 fees4 1 1 1 0 1 1 116812 123554 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win16_0)
      (Fast6.window_sound rates4 win16_1))
      (Packed.join
      (Fast6.window_sound rates4 win16_2)
      (Packed.join
      (Fast6.window_sound rates4 win16_3)
      (Fast6.window_sound rates4 win16_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
