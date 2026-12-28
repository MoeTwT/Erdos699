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

private theorem win37_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258776 260120 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win37_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 260120 261464 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win37_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261464 262809 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win37_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 262809 264153 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win37_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 264153 265498 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows37 : Covered plus4 minus4 fees4 1 1 1 0 1 1 258776 265498 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win37_0)
      (Fast6.window_sound rates4 win37_1))
      (Packed.join
      (Fast6.window_sound rates4 win37_2)
      (Packed.join
      (Fast6.window_sound rates4 win37_3)
      (Fast6.window_sound rates4 win37_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
