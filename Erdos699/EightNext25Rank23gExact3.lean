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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 30228 31572 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 31572 32916 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 32916 34261 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 34261 35605 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 35605 36950 32438249546901 37 3600000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 30228 36950 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
