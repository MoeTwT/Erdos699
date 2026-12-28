module

public import Erdos699.EightNext25Rank27eWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23522 24853 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 24853 26184 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26184 27516 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 27516 28847 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 28847 30179 14947012733976 36 1176000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 23522 30179 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
