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

private theorem win35_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 245332 246676 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win35_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 246676 248020 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win35_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 248020 249365 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win35_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 249365 250709 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win35_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 250709 252054 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows35 : Covered plus4 minus4 fees4 1 1 1 0 1 1 245332 252054 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win35_0)
      (Fast6.window_sound rates4 win35_1))
      (Packed.join
      (Fast6.window_sound rates4 win35_2)
      (Packed.join
      (Fast6.window_sound rates4 win35_3)
      (Fast6.window_sound rates4 win35_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
