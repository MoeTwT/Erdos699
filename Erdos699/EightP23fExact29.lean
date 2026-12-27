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

private theorem win29_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 203372 204723 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win29_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 204723 206074 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win29_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 206074 207426 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win29_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 207426 208777 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win29_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 208777 210129 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows29 : Covered plus4 minus4 fees4 1 1 1 0 1 1 203372 210129 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win29_0)
      (Fast6.window_sound rates4 win29_1))
      (Packed.join
      (Fast6.window_sound rates4 win29_2)
      (Packed.join
      (Fast6.window_sound rates4 win29_3)
      (Fast6.window_sound rates4 win29_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
