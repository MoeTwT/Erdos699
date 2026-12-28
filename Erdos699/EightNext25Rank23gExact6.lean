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

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 50394 51738 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 51738 53082 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 53082 54427 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 54427 55771 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 55771 57116 32438249546901 38 3600000 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 50394 57116 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Fast6.window_sound rates4 win6_1))
      (Packed.join
      (Fast6.window_sound rates4 win6_2)
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Fast6.window_sound rates4 win6_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
