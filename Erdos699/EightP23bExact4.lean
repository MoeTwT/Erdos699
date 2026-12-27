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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 40316 41648 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 41648 42981 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42981 44314 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 44314 45647 29558127334125 36 1176000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45647 46980 29558127334125 36 1176000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 40316 46980 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Fast6.window_sound rates4 win4_1))
      (Packed.join
      (Fast6.window_sound rates4 win4_2)
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Fast6.window_sound rates4 win4_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
