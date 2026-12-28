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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 18714 20292 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 20292 21870 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 21870 23448 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23448 25027 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 25027 26605 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26605 28183 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 28183 29761 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29761 31340 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 31340 32918 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 32918 34496 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 34496 36075 26378803957190 36 1176000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 18714 36075 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_5)
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Fast6.window_sound rates4 win0_7)))
      (Packed.join
      (Fast6.window_sound rates4 win0_8)
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Fast6.window_sound rates4 win0_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
