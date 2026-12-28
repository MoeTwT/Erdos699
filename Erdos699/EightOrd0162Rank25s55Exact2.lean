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

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53436 55014 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 55014 56592 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 56592 58170 26378803957190 36 1176000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 58170 59749 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 59749 61327 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 61327 62905 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 62905 64483 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 64483 66062 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 66062 67640 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 67640 69218 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69218 70797 26378803957190 37 1176000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 53436 70797 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Fast6.window_sound rates4 win2_1))
      (Packed.join
      (Fast6.window_sound rates4 win2_2)
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Fast6.window_sound rates4 win2_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_5)
      (Packed.join
      (Fast6.window_sound rates4 win2_6)
      (Fast6.window_sound rates4 win2_7)))
      (Packed.join
      (Fast6.window_sound rates4 win2_8)
      (Packed.join
      (Fast6.window_sound rates4 win2_9)
      (Fast6.window_sound rates4 win2_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
