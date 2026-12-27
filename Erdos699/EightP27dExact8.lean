module

public import Erdos699.EightP27dWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 58906 60258 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 60258 61611 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 61611 62964 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 62964 64317 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 64317 65670 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 58906 65670 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Fast6.window_sound rates4 win8_1))
      (Packed.join
      (Fast6.window_sound rates4 win8_2)
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Fast6.window_sound rates4 win8_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
