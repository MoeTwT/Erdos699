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

private theorem win30_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 210129 211480 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win30_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 211480 212831 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win30_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 212831 214183 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win30_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 214183 215534 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win30_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 215534 216886 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows30 : Covered plus4 minus4 fees4 1 1 1 0 1 1 210129 216886 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win30_0)
      (Fast6.window_sound rates4 win30_1))
      (Packed.join
      (Fast6.window_sound rates4 win30_2)
      (Packed.join
      (Fast6.window_sound rates4 win30_3)
      (Fast6.window_sound rates4 win30_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
