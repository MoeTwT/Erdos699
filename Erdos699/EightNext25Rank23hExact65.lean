module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win65_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 451997 453348 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win65_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 453348 454699 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win65_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 454699 456050 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win65_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 456050 457401 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win65_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 457401 458752 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows65 : Covered plus4 minus4 fees4 1 1 1 0 1 1 451997 458752 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win65_0)
      (Fast6.window_sound rates4 win65_1))
      (Packed.join
      (Fast6.window_sound rates4 win65_2)
      (Packed.join
      (Fast6.window_sound rates4 win65_3)
      (Fast6.window_sound rates4 win65_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
