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

private theorem win50_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 346162 347506 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win50_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 347506 348850 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win50_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 348850 350195 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win50_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 350195 351539 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win50_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 351539 352884 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows50 : Covered plus4 minus4 fees4 1 1 1 0 1 1 346162 352884 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win50_0)
      (Fast6.window_sound rates4 win50_1))
      (Packed.join
      (Fast6.window_sound rates4 win50_2)
      (Packed.join
      (Fast6.window_sound rates4 win50_3)
      (Fast6.window_sound rates4 win50_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
