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

private theorem win18_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131058 132402 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win18_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 132402 133746 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win18_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133746 135091 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win18_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135091 136435 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win18_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 136435 137780 32438249546901 39 3600000 = true := by
  decide +kernel

theorem windows18 : Covered plus4 minus4 fees4 1 1 1 0 1 1 131058 137780 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win18_0)
      (Fast6.window_sound rates4 win18_1))
      (Packed.join
      (Fast6.window_sound rates4 win18_2)
      (Packed.join
      (Fast6.window_sound rates4 win18_3)
      (Fast6.window_sound rates4 win18_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
