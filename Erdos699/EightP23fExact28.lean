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

private theorem win28_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 196616 197967 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win28_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 197967 199318 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win28_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 199318 200669 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win28_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 200669 202020 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win28_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 202020 203372 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows28 : Covered plus4 minus4 fees4 1 1 1 0 1 1 196616 203372 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win28_0)
      (Fast6.window_sound rates4 win28_1))
      (Packed.join
      (Fast6.window_sound rates4 win28_2)
      (Packed.join
      (Fast6.window_sound rates4 win28_3)
      (Fast6.window_sound rates4 win28_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
