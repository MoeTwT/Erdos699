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

private theorem win21_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 149318 150669 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win21_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 150669 152020 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win21_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 152020 153372 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win21_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 153372 154723 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win21_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 154723 156075 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows21 : Covered plus4 minus4 fees4 1 1 1 0 1 1 149318 156075 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win21_0)
      (Fast6.window_sound rates4 win21_1))
      (Packed.join
      (Fast6.window_sound rates4 win21_2)
      (Packed.join
      (Fast6.window_sound rates4 win21_3)
      (Fast6.window_sound rates4 win21_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
