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

private theorem win28_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 198278 199622 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win28_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 199622 200966 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win28_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 200966 202311 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win28_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 202311 203655 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win28_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 203655 205000 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows28 : Covered plus4 minus4 fees4 1 1 1 0 1 1 198278 205000 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win28_0)
      (Fast6.window_sound rates4 win28_1))
      (Packed.join
      (Fast6.window_sound rates4 win28_2)
      (Packed.join
      (Fast6.window_sound rates4 win28_3)
      (Fast6.window_sound rates4 win28_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
