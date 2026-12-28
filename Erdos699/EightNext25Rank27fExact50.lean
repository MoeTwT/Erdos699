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

private theorem win50_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 346025 347373 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win50_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 347373 348721 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win50_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 348721 350069 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win50_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 350069 351417 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win50_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 351417 352766 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows50 : Covered plus4 minus4 fees4 1 1 1 0 1 1 346025 352766 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win50_0)
      (Fast6.window_sound rates4 win50_1))
      (Packed.join
      (Fast6.window_sound rates4 win50_2)
      (Packed.join
      (Fast6.window_sound rates4 win50_3)
      (Fast6.window_sound rates4 win50_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
