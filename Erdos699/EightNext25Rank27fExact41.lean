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

private theorem win41_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 285351 286699 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win41_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 286699 288047 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win41_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 288047 289395 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win41_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 289395 290743 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win41_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 290743 292092 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows41 : Covered plus4 minus4 fees4 1 1 1 0 1 1 285351 292092 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win41_0)
      (Fast6.window_sound rates4 win41_1))
      (Packed.join
      (Fast6.window_sound rates4 win41_2)
      (Packed.join
      (Fast6.window_sound rates4 win41_3)
      (Fast6.window_sound rates4 win41_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
