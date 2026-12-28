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

private theorem win23_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 156665 157996 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win23_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 157996 159327 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win23_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 159327 160659 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win23_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 160659 161990 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win23_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 161990 163322 14947012733976 38 1176000 = true := by
  decide +kernel

theorem windows23 : Covered plus4 minus4 fees4 1 1 1 0 1 1 156665 163322 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win23_0)
      (Fast6.window_sound rates4 win23_1))
      (Packed.join
      (Fast6.window_sound rates4 win23_2)
      (Packed.join
      (Fast6.window_sound rates4 win23_3)
      (Fast6.window_sound rates4 win23_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
