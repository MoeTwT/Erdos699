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

private theorem win26_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 183102 184453 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win26_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 184453 185804 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win26_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 185804 187156 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win26_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 187156 188507 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win26_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 188507 189859 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows26 : Covered plus4 minus4 fees4 1 1 1 0 1 1 183102 189859 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win26_0)
      (Fast6.window_sound rates4 win26_1))
      (Packed.join
      (Fast6.window_sound rates4 win26_2)
      (Packed.join
      (Fast6.window_sound rates4 win26_3)
      (Fast6.window_sound rates4 win26_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
