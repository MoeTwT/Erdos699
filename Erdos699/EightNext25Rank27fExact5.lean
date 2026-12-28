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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 42655 44003 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 44003 45351 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 45351 46700 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 46700 48048 29459625035212 38 3600000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 48048 49397 29459625035212 38 3600000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 42655 49397 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Fast6.window_sound rates4 win5_1))
      (Packed.join
      (Fast6.window_sound rates4 win5_2)
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Fast6.window_sound rates4 win5_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
