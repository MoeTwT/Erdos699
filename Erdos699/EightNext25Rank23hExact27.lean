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

private theorem win27_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 195320 196670 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win27_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 196670 198021 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win27_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 198021 199372 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win27_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 199372 200723 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win27_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 200723 202074 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows27 : Covered plus4 minus4 fees4 1 1 1 0 1 1 195320 202074 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win27_0)
      (Fast6.window_sound rates4 win27_1))
      (Packed.join
      (Fast6.window_sound rates4 win27_2)
      (Packed.join
      (Fast6.window_sound rates4 win27_3)
      (Fast6.window_sound rates4 win27_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
