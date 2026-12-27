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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 52142 53494 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53494 54847 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 54847 56200 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 56200 57553 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 57553 58906 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 52142 58906 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Fast6.window_sound rates4 win7_1))
      (Packed.join
      (Fast6.window_sound rates4 win7_2)
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Fast6.window_sound rates4 win7_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
