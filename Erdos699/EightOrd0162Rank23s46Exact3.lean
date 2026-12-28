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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 57841 59334 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 59334 60828 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 60828 62321 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 62321 63815 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 63815 65308 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 65308 66802 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 66802 68296 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 68296 69789 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69789 71283 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 71283 72776 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 72776 74270 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win3_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 74270 75764 13196287859280 37 1176000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 57841 75764 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Packed.join
      (Fast6.window_sound rates4 win3_1)
      (Fast6.window_sound rates4 win3_2)))
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Packed.join
      (Fast6.window_sound rates4 win3_4)
      (Fast6.window_sound rates4 win3_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_6)
      (Packed.join
      (Fast6.window_sound rates4 win3_7)
      (Fast6.window_sound rates4 win3_8)))
      (Packed.join
      (Fast6.window_sound rates4 win3_9)
      (Packed.join
      (Fast6.window_sound rates4 win3_10)
      (Fast6.window_sound rates4 win3_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
