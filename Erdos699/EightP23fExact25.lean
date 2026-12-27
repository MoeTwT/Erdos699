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

private theorem win25_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 176345 177696 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win25_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 177696 179047 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win25_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 179047 180399 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win25_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 180399 181750 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win25_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 181750 183102 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows25 : Covered plus4 minus4 fees4 1 1 1 0 1 1 176345 183102 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win25_0)
      (Fast6.window_sound rates4 win25_1))
      (Packed.join
      (Fast6.window_sound rates4 win25_2)
      (Packed.join
      (Fast6.window_sound rates4 win25_3)
      (Fast6.window_sound rates4 win25_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
