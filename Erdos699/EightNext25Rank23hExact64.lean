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

private theorem win64_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 445242 446593 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win64_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 446593 447944 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win64_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 447944 449295 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win64_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 449295 450646 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win64_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 450646 451997 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows64 : Covered plus4 minus4 fees4 1 1 1 0 1 1 445242 451997 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win64_0)
      (Fast6.window_sound rates4 win64_1))
      (Packed.join
      (Fast6.window_sound rates4 win64_2)
      (Packed.join
      (Fast6.window_sound rates4 win64_3)
      (Fast6.window_sound rates4 win64_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
