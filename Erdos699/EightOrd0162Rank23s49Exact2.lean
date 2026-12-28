module

public import Erdos699.EightOrd0162Rank23s49Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 40813 42294 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42294 43775 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 43775 45256 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45256 46737 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 46737 48218 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 48218 49700 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 49700 51181 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 51181 52662 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 52662 54143 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 54143 55624 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 55624 57105 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win2_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 57105 58587 16731465079171 36 1170589 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 40813 58587 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
