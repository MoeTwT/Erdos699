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

private theorem win19_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 140982 142276 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win19_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 142276 143571 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win19_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143571 144866 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win19_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 144866 146161 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win19_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146161 147456 31420909068512 38 1176000 = true := by
  decide +kernel

theorem windows19 : Covered plus4 minus4 fees4 1 1 1 0 1 1 140982 147456 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win19_0)
      (Fast6.window_sound rates4 win19_1))
      (Packed.join
      (Fast6.window_sound rates4 win19_2)
      (Packed.join
      (Fast6.window_sound rates4 win19_3)
      (Fast6.window_sound rates4 win19_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
