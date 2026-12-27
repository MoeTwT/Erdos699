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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 30578 31929 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 31929 33280 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 33280 34631 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 34631 35982 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 35982 37333 14502108001305 36 1171792 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 30578 37333 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Fast6.window_sound rates4 win4_1))
      (Packed.join
      (Fast6.window_sound rates4 win4_2)
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Fast6.window_sound rates4 win4_4))))

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
