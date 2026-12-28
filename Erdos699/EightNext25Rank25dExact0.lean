module

public import Erdos699.EightNext25Rank25dWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 18708 20034 26101471474264 35 1176000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 20034 21361 26101471474264 35 1176000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 21361 22687 26101471474264 35 1176000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 22687 24014 26101471474264 35 1176000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 24014 25341 26101471474264 35 1176000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 18708 25341 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
