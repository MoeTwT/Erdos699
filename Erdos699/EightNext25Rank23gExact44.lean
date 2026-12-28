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

private theorem win44_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 305830 307174 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win44_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 307174 308518 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win44_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 308518 309863 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win44_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 309863 311207 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win44_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 311207 312552 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows44 : Covered plus4 minus4 fees4 1 1 1 0 1 1 305830 312552 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win44_0)
      (Fast6.window_sound rates4 win44_1))
      (Packed.join
      (Fast6.window_sound rates4 win44_2)
      (Packed.join
      (Fast6.window_sound rates4 win44_3)
      (Fast6.window_sound rates4 win44_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
