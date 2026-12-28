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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 17980 19274 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 19274 20569 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 20569 21863 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 21863 23158 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23158 24453 31420909068512 35 1176000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 17980 24453 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
