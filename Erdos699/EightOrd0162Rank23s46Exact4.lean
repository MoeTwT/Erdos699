module

public import Erdos699.EightOrd0162Rank23s46Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 75764 77257 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 77257 78751 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 78751 80244 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 80244 81738 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81738 83231 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 83231 84725 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84725 86219 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 86219 87712 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87712 89206 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 89206 90699 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 90699 92193 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win4_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 92193 93687 13196287859280 37 1176000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 75764 93687 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Packed.join
      (Fast6.window_sound rates4 win4_1)
      (Fast6.window_sound rates4 win4_2)))
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Packed.join
      (Fast6.window_sound rates4 win4_4)
      (Fast6.window_sound rates4 win4_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_6)
      (Packed.join
      (Fast6.window_sound rates4 win4_7)
      (Fast6.window_sound rates4 win4_8)))
      (Packed.join
      (Fast6.window_sound rates4 win4_9)
      (Packed.join
      (Fast6.window_sound rates4 win4_10)
      (Fast6.window_sound rates4 win4_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
