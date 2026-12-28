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

private theorem win18_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 123379 124710 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win18_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 124710 126041 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win18_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 126041 127373 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win18_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 127373 128704 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win18_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 128704 130036 14947012733976 38 1176000 = true := by
  decide +kernel

theorem windows18 : Covered plus4 minus4 fees4 1 1 1 0 1 1 123379 130036 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win18_0)
      (Fast6.window_sound rates4 win18_1))
      (Packed.join
      (Fast6.window_sound rates4 win18_2)
      (Packed.join
      (Fast6.window_sound rates4 win18_3)
      (Fast6.window_sound rates4 win18_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
