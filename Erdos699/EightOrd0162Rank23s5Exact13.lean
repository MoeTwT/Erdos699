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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 253369 254917 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 254917 256465 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 256465 258013 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258013 259561 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 259561 261109 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261109 262658 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 262658 264206 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 264206 265754 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 265754 267302 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 267302 268850 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 268850 270398 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win13_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 270398 271947 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 253369 271947 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Packed.join
      (Fast6.window_sound rates4 win13_1)
      (Fast6.window_sound rates4 win13_2)))
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Packed.join
      (Fast6.window_sound rates4 win13_4)
      (Fast6.window_sound rates4 win13_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_6)
      (Packed.join
      (Fast6.window_sound rates4 win13_7)
      (Fast6.window_sound rates4 win13_8)))
      (Packed.join
      (Fast6.window_sound rates4 win13_9)
      (Packed.join
      (Fast6.window_sound rates4 win13_10)
      (Fast6.window_sound rates4 win13_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
