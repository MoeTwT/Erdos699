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

private theorem win22_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 157946 159290 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win22_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 159290 160634 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win22_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 160634 161979 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win22_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 161979 163323 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win22_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 163323 164668 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows22 : Covered plus4 minus4 fees4 1 1 1 0 1 1 157946 164668 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win22_0)
      (Fast6.window_sound rates4 win22_1))
      (Packed.join
      (Fast6.window_sound rates4 win22_2)
      (Packed.join
      (Fast6.window_sound rates4 win22_3)
      (Fast6.window_sound rates4 win22_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
