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

private theorem win24_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 163322 164653 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win24_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 164653 165984 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win24_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 165984 167316 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win24_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 167316 168647 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win24_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 168647 169979 14947012733976 38 1176000 = true := by
  decide +kernel

theorem windows24 : Covered plus4 minus4 fees4 1 1 1 0 1 1 163322 169979 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win24_0)
      (Fast6.window_sound rates4 win24_1))
      (Packed.join
      (Fast6.window_sound rates4 win24_2)
      (Packed.join
      (Fast6.window_sound rates4 win24_3)
      (Fast6.window_sound rates4 win24_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
