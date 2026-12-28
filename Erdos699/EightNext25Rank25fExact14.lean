module

public import Erdos699.EightNext25Rank25fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win14_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 108613 109907 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win14_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 109907 111202 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win14_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 111202 112497 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win14_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 112497 113792 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win14_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 113792 115087 31420909068512 37 1176000 = true := by
  decide +kernel

theorem windows14 : Covered plus4 minus4 fees4 1 1 1 0 1 1 108613 115087 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_0)
      (Fast6.window_sound rates4 win14_1))
      (Packed.join
      (Fast6.window_sound rates4 win14_2)
      (Packed.join
      (Fast6.window_sound rates4 win14_3)
      (Fast6.window_sound rates4 win14_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
