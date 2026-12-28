module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 49016 50564 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 50564 52112 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 52112 53660 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 53660 55208 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 55208 56756 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 56756 58304 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 58304 59852 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 59852 61400 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 61400 62948 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 62948 64496 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 64496 66044 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win2_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 66044 67593 36019565295464 38 3600000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 49016 67593 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
