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

private theorem win34_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 238610 239954 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win34_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239954 241298 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win34_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 241298 242643 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win34_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242643 243987 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win34_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 243987 245332 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows34 : Covered plus4 minus4 fees4 1 1 1 0 1 1 238610 245332 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win34_0)
      (Fast6.window_sound rates4 win34_1))
      (Packed.join
      (Fast6.window_sound rates4 win34_2)
      (Packed.join
      (Fast6.window_sound rates4 win34_3)
      (Fast6.window_sound rates4 win34_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
