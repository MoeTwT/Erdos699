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

private theorem win19_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 137780 139124 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win19_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 139124 140468 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win19_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 140468 141813 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win19_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 141813 143157 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win19_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 143157 144502 32438249546901 39 3600000 = true := by
  decide +kernel

theorem windows19 : Covered plus4 minus4 fees4 1 1 1 0 1 1 137780 144502 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win19_0)
      (Fast6.window_sound rates4 win19_1))
      (Packed.join
      (Fast6.window_sound rates4 win19_2)
      (Packed.join
      (Fast6.window_sound rates4 win19_3)
      (Fast6.window_sound rates4 win19_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
