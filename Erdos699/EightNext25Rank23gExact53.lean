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

private theorem win53_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 366328 367672 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win53_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 367672 369016 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win53_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 369016 370361 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win53_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 370361 371705 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win53_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 371705 373050 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows53 : Covered plus4 minus4 fees4 1 1 1 0 1 1 366328 373050 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win53_0)
      (Fast6.window_sound rates4 win53_1))
      (Packed.join
      (Fast6.window_sound rates4 win53_2)
      (Packed.join
      (Fast6.window_sound rates4 win53_3)
      (Fast6.window_sound rates4 win53_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
