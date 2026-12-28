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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 90726 92070 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 92070 93414 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 93414 94759 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 94759 96103 32438249546901 39 3600000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 96103 97448 32438249546901 39 3600000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 90726 97448 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Fast6.window_sound rates4 win12_1))
      (Packed.join
      (Fast6.window_sound rates4 win12_2)
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Fast6.window_sound rates4 win12_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
