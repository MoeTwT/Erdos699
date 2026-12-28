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

private theorem win15_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 115087 116381 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win15_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116381 117676 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win15_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 117676 118970 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win15_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 118970 120265 31420909068512 38 1176000 = true := by
  decide +kernel

private theorem win15_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 120265 121560 31420909068512 38 1176000 = true := by
  decide +kernel

theorem windows15 : Covered plus4 minus4 fees4 1 1 1 0 1 1 115087 121560 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win15_0)
      (Fast6.window_sound rates4 win15_1))
      (Packed.join
      (Fast6.window_sound rates4 win15_2)
      (Packed.join
      (Fast6.window_sound rates4 win15_3)
      (Fast6.window_sound rates4 win15_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
