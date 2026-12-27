module

public import Erdos699.EightP27aWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 28451 29795 23643449483831 36 1176000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29795 31140 23643449483831 36 1176000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 31140 32484 23643449483831 36 1176000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 32484 33829 23643449483831 36 1176000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 33829 35174 23643449483831 36 1176000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 28451 35174 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
