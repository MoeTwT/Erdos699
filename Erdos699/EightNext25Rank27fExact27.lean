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

private theorem win27_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 190969 192317 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win27_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 192317 193665 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win27_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 193665 195014 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win27_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 195014 196362 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win27_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 196362 197711 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows27 : Covered plus4 minus4 fees4 1 1 1 0 1 1 190969 197711 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win27_0)
      (Fast6.window_sound rates4 win27_1))
      (Packed.join
      (Fast6.window_sound rates4 win27_2)
      (Packed.join
      (Fast6.window_sound rates4 win27_3)
      (Fast6.window_sound rates4 win27_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
