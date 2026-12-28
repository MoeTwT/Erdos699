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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 88158 89736 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 89736 91314 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 91314 92892 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 92892 94471 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 94471 96049 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 96049 97627 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 97627 99205 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 99205 100784 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 100784 102362 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102362 103940 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 103940 105519 26378803957190 37 1176000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 88158 105519 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Fast6.window_sound rates4 win4_1))
      (Packed.join
      (Fast6.window_sound rates4 win4_2)
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Fast6.window_sound rates4 win4_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_5)
      (Packed.join
      (Fast6.window_sound rates4 win4_6)
      (Fast6.window_sound rates4 win4_7)))
      (Packed.join
      (Fast6.window_sound rates4 win4_8)
      (Packed.join
      (Fast6.window_sound rates4 win4_9)
      (Fast6.window_sound rates4 win4_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
