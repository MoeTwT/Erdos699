module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 63838 65182 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 65182 66526 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 66526 67871 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 67871 69215 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 69215 70560 32438249546901 38 3600000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 63838 70560 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Fast6.window_sound rates4 win8_1))
      (Packed.join
      (Fast6.window_sound rates4 win8_2)
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Fast6.window_sound rates4 win8_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
