module

public import Erdos699.EightP27cWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win16_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 120169 121506 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win16_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 121506 122843 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win16_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 122843 124180 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win16_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 124180 125517 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win16_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 125517 126855 28892186357591 38 1176000 = true := by
  decide +kernel

theorem windows16 : Covered plus4 minus4 fees4 1 1 1 0 1 1 120169 126855 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win16_0)
      (Fast6.window_sound rates4 win16_1))
      (Packed.join
      (Fast6.window_sound rates4 win16_2)
      (Packed.join
      (Fast6.window_sound rates4 win16_3)
      (Fast6.window_sound rates4 win16_4))))

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
