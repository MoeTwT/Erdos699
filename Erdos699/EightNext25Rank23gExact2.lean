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

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 23506 24850 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 24850 26194 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 26194 27539 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 27539 28883 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 28883 30228 32438249546901 37 3600000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 23506 30228 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Fast6.window_sound rates4 win2_1))
      (Packed.join
      (Fast6.window_sound rates4 win2_2)
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Fast6.window_sound rates4 win2_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
