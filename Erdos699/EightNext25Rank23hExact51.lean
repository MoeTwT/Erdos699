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

private theorem win51_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 357432 358782 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win51_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 358782 360133 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win51_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 360133 361484 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win51_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 361484 362835 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win51_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 362835 364186 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows51 : Covered plus4 minus4 fees4 1 1 1 0 1 1 357432 364186 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win51_0)
      (Fast6.window_sound rates4 win51_1))
      (Packed.join
      (Fast6.window_sound rates4 win51_2)
      (Packed.join
      (Fast6.window_sound rates4 win51_3)
      (Fast6.window_sound rates4 win51_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
