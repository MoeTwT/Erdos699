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

private theorem win20_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 142562 143913 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win20_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143913 145264 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win20_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 145264 146615 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win20_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146615 147966 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win20_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 147966 149318 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows20 : Covered plus4 minus4 fees4 1 1 1 0 1 1 142562 149318 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win20_0)
      (Fast6.window_sound rates4 win20_1))
      (Packed.join
      (Fast6.window_sound rates4 win20_2)
      (Packed.join
      (Fast6.window_sound rates4 win20_3)
      (Fast6.window_sound rates4 win20_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
