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

private theorem win27_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 189859 191210 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win27_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 191210 192561 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win27_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 192561 193913 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win27_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 193913 195264 21020995971579 38 1176000 = true := by
  decide +kernel

private theorem win27_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 195264 196616 21020995971579 38 1176000 = true := by
  decide +kernel

theorem windows27 : Covered plus4 minus4 fees4 1 1 1 0 1 1 189859 196616 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win27_0)
      (Fast6.window_sound rates4 win27_1))
      (Packed.join
      (Fast6.window_sound rates4 win27_2)
      (Packed.join
      (Fast6.window_sound rates4 win27_3)
      (Fast6.window_sound rates4 win27_4))))

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
