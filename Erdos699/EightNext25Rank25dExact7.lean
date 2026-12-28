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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 65139 66465 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 66465 67792 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 67792 69118 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69118 70445 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 70445 71772 26101471474264 37 1176000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 65139 71772 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Fast6.window_sound rates4 win7_1))
      (Packed.join
      (Fast6.window_sound rates4 win7_2)
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Fast6.window_sound rates4 win7_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
