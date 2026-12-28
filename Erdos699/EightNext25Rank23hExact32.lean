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

private theorem win32_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 229093 230444 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win32_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 230444 231795 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win32_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 231795 233146 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win32_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 233146 234497 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win32_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 234497 235848 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows32 : Covered plus4 minus4 fees4 1 1 1 0 1 1 229093 235848 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win32_0)
      (Fast6.window_sound rates4 win32_1))
      (Packed.join
      (Fast6.window_sound rates4 win32_2)
      (Packed.join
      (Fast6.window_sound rates4 win32_3)
      (Fast6.window_sound rates4 win32_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
