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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 80299 81631 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81631 82964 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 82964 84296 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84296 85629 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85629 86962 29558127334125 37 1176000 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 80299 86962 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Fast6.window_sound rates4 win10_1))
      (Packed.join
      (Fast6.window_sound rates4 win10_2)
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Fast6.window_sound rates4 win10_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
