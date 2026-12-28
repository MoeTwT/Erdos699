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

private theorem win32_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 225166 226510 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win32_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 226510 227854 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win32_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 227854 229199 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win32_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 229199 230543 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win32_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 230543 231888 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows32 : Covered plus4 minus4 fees4 1 1 1 0 1 1 225166 231888 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win32_0)
      (Fast6.window_sound rates4 win32_1))
      (Packed.join
      (Fast6.window_sound rates4 win32_2)
      (Packed.join
      (Fast6.window_sound rates4 win32_3)
      (Fast6.window_sound rates4 win32_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
