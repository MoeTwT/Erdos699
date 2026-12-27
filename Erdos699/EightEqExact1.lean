module

public import Erdos699.EightEqWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 9666 11008 17763564664497 31 162027 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 11008 12351 17763564664497 31 162027 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 12351 13693 17763564664497 32 162027 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 13693 15036 17763564664497 32 162027 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 15036 16379 17763564664497 32 162027 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 9666 16379 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
