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

private theorem win42_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 292386 293730 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win42_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 293730 295074 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win42_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 295074 296419 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win42_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 296419 297763 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win42_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 297763 299108 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows42 : Covered plus4 minus4 fees4 1 1 1 0 1 1 292386 299108 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win42_0)
      (Fast6.window_sound rates4 win42_1))
      (Packed.join
      (Fast6.window_sound rates4 win42_2)
      (Packed.join
      (Fast6.window_sound rates4 win42_3)
      (Fast6.window_sound rates4 win42_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
