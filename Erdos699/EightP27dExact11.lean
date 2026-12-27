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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 79198 80550 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 80550 81903 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81903 83255 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 83255 84608 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84608 85961 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 79198 85961 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Fast6.window_sound rates4 win11_1))
      (Packed.join
      (Fast6.window_sound rates4 win11_2)
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Fast6.window_sound rates4 win11_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
