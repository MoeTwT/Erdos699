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

private theorem win40_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 278942 280286 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win40_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 280286 281630 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win40_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 281630 282975 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win40_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 282975 284319 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win40_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 284319 285664 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows40 : Covered plus4 minus4 fees4 1 1 1 0 1 1 278942 285664 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win40_0)
      (Fast6.window_sound rates4 win40_1))
      (Packed.join
      (Fast6.window_sound rates4 win40_2)
      (Packed.join
      (Fast6.window_sound rates4 win40_3)
      (Fast6.window_sound rates4 win40_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
