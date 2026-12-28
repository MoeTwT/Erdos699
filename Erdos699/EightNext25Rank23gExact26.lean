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

private theorem win26_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 184834 186178 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win26_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 186178 187522 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win26_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 187522 188867 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win26_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 188867 190211 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win26_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 190211 191556 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows26 : Covered plus4 minus4 fees4 1 1 1 0 1 1 184834 191556 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win26_0)
      (Fast6.window_sound rates4 win26_1))
      (Packed.join
      (Fast6.window_sound rates4 win26_2)
      (Packed.join
      (Fast6.window_sound rates4 win26_3)
      (Fast6.window_sound rates4 win26_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
