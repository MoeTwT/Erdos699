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

private theorem win31_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 216886 218237 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win31_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 218237 219588 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win31_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 219588 220940 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win31_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 220940 222291 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win31_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 222291 223643 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows31 : Covered plus4 minus4 fees4 1 1 1 0 1 1 216886 223643 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win31_0)
      (Fast6.window_sound rates4 win31_1))
      (Packed.join
      (Fast6.window_sound rates4 win31_2)
      (Packed.join
      (Fast6.window_sound rates4 win31_3)
      (Fast6.window_sound rates4 win31_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
