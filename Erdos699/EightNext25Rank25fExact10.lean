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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 82718 84012 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84012 85307 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85307 86601 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 86601 87896 31420909068512 37 1176000 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87896 89191 31420909068512 37 1176000 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 82718 89191 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Fast6.window_sound rates4 win10_1))
      (Packed.join
      (Fast6.window_sound rates4 win10_2)
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Fast6.window_sound rates4 win10_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
