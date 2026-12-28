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

private theorem win23_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 164668 166012 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win23_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 166012 167356 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win23_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 167356 168701 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win23_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 168701 170045 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win23_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 170045 171390 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows23 : Covered plus4 minus4 fees4 1 1 1 0 1 1 164668 171390 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win23_0)
      (Fast6.window_sound rates4 win23_1))
      (Packed.join
      (Fast6.window_sound rates4 win23_2)
      (Packed.join
      (Fast6.window_sound rates4 win23_3)
      (Fast6.window_sound rates4 win23_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
