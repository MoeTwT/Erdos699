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

private theorem win28_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 197711 199059 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win28_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 199059 200407 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win28_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 200407 201755 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win28_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 201755 203103 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win28_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 203103 204452 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows28 : Covered plus4 minus4 fees4 1 1 1 0 1 1 197711 204452 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win28_0)
      (Fast6.window_sound rates4 win28_1))
      (Packed.join
      (Fast6.window_sound rates4 win28_2)
      (Packed.join
      (Fast6.window_sound rates4 win28_3)
      (Fast6.window_sound rates4 win28_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
