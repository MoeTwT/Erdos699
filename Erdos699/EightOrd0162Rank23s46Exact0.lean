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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 4073 5566 13196287859280 33 1176000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 5566 7060 13196287859280 33 1176000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 7060 8553 13196287859280 34 1176000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 8553 10047 13196287859280 34 1176000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 10047 11540 13196287859280 34 1176000 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 11540 13034 13196287859280 34 1176000 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 13034 14527 13196287859280 34 1176000 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 14527 16021 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 16021 17514 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 17514 19008 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 19008 20501 13196287859280 35 1176000 = true := by
  decide +kernel

private theorem win0_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 20501 21995 13196287859280 35 1176000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 4073 21995 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Packed.join
      (Fast6.window_sound rates4 win0_1)
      (Fast6.window_sound rates4 win0_2)))
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Packed.join
      (Fast6.window_sound rates4 win0_4)
      (Fast6.window_sound rates4 win0_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Fast6.window_sound rates4 win0_8)))
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Packed.join
      (Fast6.window_sound rates4 win0_10)
      (Fast6.window_sound rates4 win0_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
