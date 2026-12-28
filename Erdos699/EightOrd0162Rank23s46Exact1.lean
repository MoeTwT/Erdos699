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

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 21995 23488 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23488 24982 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 24982 26475 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26475 27969 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 27969 29462 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29462 30956 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 30956 32450 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 32450 33943 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 33943 35437 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 35437 36930 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 36930 38424 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win1_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 38424 39918 13196287859280 36 1176000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 21995 39918 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Packed.join
      (Fast6.window_sound rates4 win1_1)
      (Fast6.window_sound rates4 win1_2)))
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Packed.join
      (Fast6.window_sound rates4 win1_4)
      (Fast6.window_sound rates4 win1_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_6)
      (Packed.join
      (Fast6.window_sound rates4 win1_7)
      (Fast6.window_sound rates4 win1_8)))
      (Packed.join
      (Fast6.window_sound rates4 win1_9)
      (Packed.join
      (Fast6.window_sound rates4 win1_10)
      (Fast6.window_sound rates4 win1_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
