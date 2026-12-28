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

private theorem win41_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 285664 287008 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win41_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 287008 288352 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win41_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 288352 289697 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win41_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 289697 291041 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win41_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 291041 292386 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows41 : Covered plus4 minus4 fees4 1 1 1 0 1 1 285664 292386 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win41_0)
      (Fast6.window_sound rates4 win41_1))
      (Packed.join
      (Fast6.window_sound rates4 win41_2)
      (Packed.join
      (Fast6.window_sound rates4 win41_3)
      (Fast6.window_sound rates4 win41_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
