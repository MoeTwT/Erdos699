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

private theorem win32_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 223643 224994 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win32_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 224994 226345 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win32_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 226345 227697 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win32_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 227697 229048 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win32_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 229048 230400 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows32 : Covered plus4 minus4 fees4 1 1 1 0 1 1 223643 230400 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win32_0)
      (Fast6.window_sound rates4 win32_1))
      (Packed.join
      (Fast6.window_sound rates4 win32_2)
      (Packed.join
      (Fast6.window_sound rates4 win32_3)
      (Fast6.window_sound rates4 win32_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
