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

private theorem win36_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 256112 257462 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win36_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 257462 258813 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win36_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258813 260164 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win36_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 260164 261515 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win36_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261515 262866 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows36 : Covered plus4 minus4 fees4 1 1 1 0 1 1 256112 262866 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win36_0)
      (Fast6.window_sound rates4 win36_1))
      (Packed.join
      (Fast6.window_sound rates4 win36_2)
      (Packed.join
      (Fast6.window_sound rates4 win36_3)
      (Fast6.window_sound rates4 win36_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
