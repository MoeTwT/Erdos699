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

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 39918 41411 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 41411 42905 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42905 44398 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 44398 45892 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45892 47385 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 47385 48879 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 48879 50373 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 50373 51866 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 51866 53360 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53360 54853 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 54853 56347 13196287859280 36 1176000 = true := by
  decide +kernel

private theorem win2_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 56347 57841 13196287859280 36 1176000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 39918 57841 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Packed.join
      (Fast6.window_sound rates4 win2_1)
      (Fast6.window_sound rates4 win2_2)))
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Packed.join
      (Fast6.window_sound rates4 win2_4)
      (Fast6.window_sound rates4 win2_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_6)
      (Packed.join
      (Fast6.window_sound rates4 win2_7)
      (Fast6.window_sound rates4 win2_8)))
      (Packed.join
      (Fast6.window_sound rates4 win2_9)
      (Packed.join
      (Fast6.window_sound rates4 win2_10)
      (Fast6.window_sound rates4 win2_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
