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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23823 25174 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 25174 26525 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26525 27876 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 27876 29227 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29227 30578 14502108001305 36 1171792 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 23823 30578 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
