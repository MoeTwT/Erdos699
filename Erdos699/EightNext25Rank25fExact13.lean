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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102139 103433 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 103433 104728 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 104728 106023 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 106023 107318 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 107318 108613 31420909068512 37 1176000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 102139 108613 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Fast6.window_sound rates4 win13_1))
      (Packed.join
      (Fast6.window_sound rates4 win13_2)
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Fast6.window_sound rates4 win13_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
