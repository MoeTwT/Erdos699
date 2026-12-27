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

private theorem win22_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 156075 157426 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win22_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 157426 158777 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win22_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 158777 160129 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win22_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 160129 161480 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win22_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 161480 162832 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows22 : Covered plus4 minus4 fees4 1 1 1 0 1 1 156075 162832 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win22_0)
      (Fast6.window_sound rates4 win22_1))
      (Packed.join
      (Fast6.window_sound rates4 win22_2)
      (Packed.join
      (Fast6.window_sound rates4 win22_3)
      (Fast6.window_sound rates4 win22_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
