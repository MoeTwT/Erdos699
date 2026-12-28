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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 91671 92997 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 92997 94324 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 94324 95650 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 95650 96977 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 96977 98304 26101471474264 37 1176000 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 91671 98304 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Fast6.window_sound rates4 win11_1))
      (Packed.join
      (Fast6.window_sound rates4 win11_2)
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Fast6.window_sound rates4 win11_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
