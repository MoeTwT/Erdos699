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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 46717 48068 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 48068 49419 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 49419 50770 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 50770 52121 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 52121 53472 36917140067140 38 3586198 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 46717 53472 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Fast6.window_sound rates4 win5_1))
      (Packed.join
      (Fast6.window_sound rates4 win5_2)
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Fast6.window_sound rates4 win5_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
