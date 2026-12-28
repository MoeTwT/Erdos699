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

private theorem win48_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 332718 334062 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win48_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 334062 335406 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win48_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 335406 336751 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win48_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 336751 338095 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win48_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 338095 339440 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows48 : Covered plus4 minus4 fees4 1 1 1 0 1 1 332718 339440 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win48_0)
      (Fast6.window_sound rates4 win48_1))
      (Packed.join
      (Fast6.window_sound rates4 win48_2)
      (Packed.join
      (Fast6.window_sound rates4 win48_3)
      (Fast6.window_sound rates4 win48_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
