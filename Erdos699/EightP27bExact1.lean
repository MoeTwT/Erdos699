module

public import Erdos699.EightP27bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 10312 11663 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 11663 13014 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 13014 14365 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 14365 15716 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 15716 17067 14502108001305 35 1171792 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 10312 17067 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
