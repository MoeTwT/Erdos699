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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 129533 131026 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 131026 132520 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 132520 134013 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 134013 135507 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 135507 137000 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 137000 138494 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 138494 139988 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 139988 141481 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 141481 142975 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 142975 144468 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 144468 145962 13196287859280 38 1176000 = true := by
  decide +kernel

private theorem win7_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 145962 147456 13196287859280 38 1176000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 129533 147456 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Packed.join
      (Fast6.window_sound rates4 win7_1)
      (Fast6.window_sound rates4 win7_2)))
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Packed.join
      (Fast6.window_sound rates4 win7_4)
      (Fast6.window_sound rates4 win7_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_6)
      (Packed.join
      (Fast6.window_sound rates4 win7_7)
      (Fast6.window_sound rates4 win7_8)))
      (Packed.join
      (Fast6.window_sound rates4 win7_9)
      (Packed.join
      (Fast6.window_sound rates4 win7_10)
      (Fast6.window_sound rates4 win7_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
