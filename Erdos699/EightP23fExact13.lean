module

public import Erdos699.EightP23fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 95264 96615 21020995971579 37 1176000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 96615 97966 21020995971579 37 1176000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 97966 99318 21020995971579 37 1176000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 99318 100669 21020995971579 37 1176000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 100669 102021 21020995971579 37 1176000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 95264 102021 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Fast6.window_sound rates4 win13_1))
      (Packed.join
      (Fast6.window_sound rates4 win13_2)
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Fast6.window_sound rates4 win13_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
