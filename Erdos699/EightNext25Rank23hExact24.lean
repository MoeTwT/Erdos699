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

private theorem win24_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 175056 176406 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win24_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 176406 177757 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win24_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 177757 179108 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win24_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 179108 180459 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win24_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 180459 181810 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows24 : Covered plus4 minus4 fees4 1 1 1 0 1 1 175056 181810 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win24_0)
      (Fast6.window_sound rates4 win24_1))
      (Packed.join
      (Fast6.window_sound rates4 win24_2)
      (Packed.join
      (Fast6.window_sound rates4 win24_3)
      (Fast6.window_sound rates4 win24_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
