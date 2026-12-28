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

private theorem win39_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 272220 273564 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win39_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 273564 274908 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win39_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 274908 276253 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win39_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 276253 277597 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win39_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 277597 278942 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows39 : Covered plus4 minus4 fees4 1 1 1 0 1 1 272220 278942 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win39_0)
      (Fast6.window_sound rates4 win39_1))
      (Packed.join
      (Fast6.window_sound rates4 win39_2)
      (Packed.join
      (Fast6.window_sound rates4 win39_3)
      (Fast6.window_sound rates4 win39_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
