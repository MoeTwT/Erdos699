module

public import Erdos699.EightOrd0162Rank25s55Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 36075 37653 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 37653 39231 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 39231 40809 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 40809 42388 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42388 43966 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 43966 45544 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45544 47122 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 47122 48701 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 48701 50279 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 50279 51857 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 51857 53436 26378803957190 36 1176000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 36075 53436 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_5)
      (Packed.join
      (Fast6.window_sound rates4 win1_6)
      (Fast6.window_sound rates4 win1_7)))
      (Packed.join
      (Fast6.window_sound rates4 win1_8)
      (Packed.join
      (Fast6.window_sound rates4 win1_9)
      (Fast6.window_sound rates4 win1_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
