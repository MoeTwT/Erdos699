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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85038 86364 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 86364 87691 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87691 89017 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 89017 90344 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 90344 91671 26101471474264 37 1176000 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 85038 91671 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Fast6.window_sound rates4 win10_1))
      (Packed.join
      (Fast6.window_sound rates4 win10_2)
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Fast6.window_sound rates4 win10_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
