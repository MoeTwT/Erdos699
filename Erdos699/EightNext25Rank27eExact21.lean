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

private theorem win21_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143350 144681 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win21_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 144681 146013 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win21_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146013 147344 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win21_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 147344 148676 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win21_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 148676 150008 14947012733976 38 1176000 = true := by
  decide +kernel

theorem windows21 : Covered plus4 minus4 fees4 1 1 1 0 1 1 143350 150008 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win21_0)
      (Fast6.window_sound rates4 win21_1))
      (Packed.join
      (Fast6.window_sound rates4 win21_2)
      (Packed.join
      (Fast6.window_sound rates4 win21_3)
      (Fast6.window_sound rates4 win21_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
