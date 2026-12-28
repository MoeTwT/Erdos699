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

private theorem win55_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 379772 381116 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win55_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 381116 382460 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win55_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 382460 383805 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win55_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 383805 385149 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win55_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 385149 386494 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows55 : Covered plus4 minus4 fees4 1 1 1 0 1 1 379772 386494 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win55_0)
      (Fast6.window_sound rates4 win55_1))
      (Packed.join
      (Fast6.window_sound rates4 win55_2)
      (Packed.join
      (Fast6.window_sound rates4 win55_3)
      (Fast6.window_sound rates4 win55_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
