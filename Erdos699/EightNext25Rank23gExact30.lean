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

private theorem win30_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 211722 213066 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win30_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 213066 214410 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win30_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 214410 215755 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win30_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 215755 217099 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win30_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 217099 218444 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows30 : Covered plus4 minus4 fees4 1 1 1 0 1 1 211722 218444 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win30_0)
      (Fast6.window_sound rates4 win30_1))
      (Packed.join
      (Fast6.window_sound rates4 win30_2)
      (Packed.join
      (Fast6.window_sound rates4 win30_3)
      (Fast6.window_sound rates4 win30_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
