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

private theorem win16_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 309102 310650 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 310650 312198 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 312198 313746 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 313746 315294 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 315294 316842 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 316842 318391 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 318391 319939 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 319939 321487 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 321487 323035 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 323035 324583 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 324583 326131 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win16_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 326131 327680 36019565295464 41 3600000 = true := by
  decide +kernel

theorem windows16 : Covered plus4 minus4 fees4 1 1 1 0 1 1 309102 327680 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win16_0)
      (Packed.join
      (Fast6.window_sound rates4 win16_1)
      (Fast6.window_sound rates4 win16_2)))
      (Packed.join
      (Fast6.window_sound rates4 win16_3)
      (Packed.join
      (Fast6.window_sound rates4 win16_4)
      (Fast6.window_sound rates4 win16_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win16_6)
      (Packed.join
      (Fast6.window_sound rates4 win16_7)
      (Fast6.window_sound rates4 win16_8)))
      (Packed.join
      (Fast6.window_sound rates4 win16_9)
      (Packed.join
      (Fast6.window_sound rates4 win16_10)
      (Fast6.window_sound rates4 win16_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
