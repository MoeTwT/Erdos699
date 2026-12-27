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

private theorem win24_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 169589 170940 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win24_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 170940 172291 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win24_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 172291 173642 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win24_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 173642 174993 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win24_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 174993 176345 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows24 : Covered plus4 minus4 fees4 1 1 1 0 1 1 169589 176345 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win24_0)
      (Fast6.window_sound rates4 win24_1))
      (Packed.join
      (Fast6.window_sound rates4 win24_2)
      (Packed.join
      (Fast6.window_sound rates4 win24_3)
      (Fast6.window_sound rates4 win24_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
