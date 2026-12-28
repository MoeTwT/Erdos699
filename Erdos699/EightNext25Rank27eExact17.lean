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

private theorem win17_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116722 118053 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win17_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 118053 119384 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win17_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119384 120716 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win17_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 120716 122047 14947012733976 38 1176000 = true := by
  decide +kernel

private theorem win17_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 122047 123379 14947012733976 38 1176000 = true := by
  decide +kernel

theorem windows17 : Covered plus4 minus4 fees4 1 1 1 0 1 1 116722 123379 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win17_0)
      (Fast6.window_sound rates4 win17_1))
      (Packed.join
      (Fast6.window_sound rates4 win17_2)
      (Packed.join
      (Fast6.window_sound rates4 win17_3)
      (Fast6.window_sound rates4 win17_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
