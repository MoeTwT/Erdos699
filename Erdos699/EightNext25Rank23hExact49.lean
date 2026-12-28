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

private theorem win49_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 343922 345273 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win49_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 345273 346624 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win49_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 346624 347975 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win49_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 347975 349326 36917140067140 41 3586198 = true := by
  decide +kernel

private theorem win49_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 349326 350677 36917140067140 41 3586198 = true := by
  decide +kernel

theorem windows49 : Covered plus4 minus4 fees4 1 1 1 0 1 1 343922 350677 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win49_0)
      (Fast6.window_sound rates4 win49_1))
      (Packed.join
      (Fast6.window_sound rates4 win49_2)
      (Packed.join
      (Fast6.window_sound rates4 win49_3)
      (Fast6.window_sound rates4 win49_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
