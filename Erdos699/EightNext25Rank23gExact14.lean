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

private theorem win14_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 104170 105514 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win14_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 105514 106858 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win14_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 106858 108203 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win14_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 108203 109547 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win14_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 109547 110892 32438249546901 39 3600000 = true := by
  decide +kernel

theorem windows14 : Covered plus4 minus4 fees4 1 1 1 0 1 1 104170 110892 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_0)
      (Fast6.window_sound rates4 win14_1))
      (Packed.join
      (Fast6.window_sound rates4 win14_2)
      (Packed.join
      (Fast6.window_sound rates4 win14_3)
      (Fast6.window_sound rates4 win14_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
