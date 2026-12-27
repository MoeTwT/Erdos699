module

public import Erdos699.EightP23bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53644 54976 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 54976 56309 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 56309 57642 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 57642 58975 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 58975 60308 29558127334125 37 1176000 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 53644 60308 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Fast6.window_sound rates4 win6_1))
      (Packed.join
      (Fast6.window_sound rates4 win6_2)
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Fast6.window_sound rates4 win6_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
