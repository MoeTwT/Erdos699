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

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 58506 59832 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 59832 61159 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 61159 62485 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 62485 63812 26101471474264 37 1176000 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 63812 65139 26101471474264 37 1176000 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 58506 65139 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Fast6.window_sound rates4 win6_1))
      (Packed.join
      (Fast6.window_sound rates4 win6_2)
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Fast6.window_sound rates4 win6_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
