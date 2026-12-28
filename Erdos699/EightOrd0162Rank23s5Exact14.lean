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

private theorem win14_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 271947 273495 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 273495 275043 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 275043 276591 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 276591 278139 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 278139 279687 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 279687 281235 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 281235 282783 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 282783 284331 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 284331 285879 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 285879 287427 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 287427 288975 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win14_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 288975 290524 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows14 : Covered plus4 minus4 fees4 1 1 1 0 1 1 271947 290524 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_0)
      (Packed.join
      (Fast6.window_sound rates4 win14_1)
      (Fast6.window_sound rates4 win14_2)))
      (Packed.join
      (Fast6.window_sound rates4 win14_3)
      (Packed.join
      (Fast6.window_sound rates4 win14_4)
      (Fast6.window_sound rates4 win14_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_6)
      (Packed.join
      (Fast6.window_sound rates4 win14_7)
      (Fast6.window_sound rates4 win14_8)))
      (Packed.join
      (Fast6.window_sound rates4 win14_9)
      (Packed.join
      (Fast6.window_sound rates4 win14_10)
      (Fast6.window_sound rates4 win14_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
