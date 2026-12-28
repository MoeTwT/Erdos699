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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 86171 87719 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 87719 89267 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 89267 90815 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 90815 92363 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 92363 93911 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 93911 95459 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 95459 97007 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 97007 98555 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 98555 100103 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 100103 101651 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 101651 103199 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win4_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 103199 104748 36019565295464 39 3600000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 86171 104748 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Packed.join
      (Fast6.window_sound rates4 win4_1)
      (Fast6.window_sound rates4 win4_2)))
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Packed.join
      (Fast6.window_sound rates4 win4_4)
      (Fast6.window_sound rates4 win4_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_6)
      (Packed.join
      (Fast6.window_sound rates4 win4_7)
      (Fast6.window_sound rates4 win4_8)))
      (Packed.join
      (Fast6.window_sound rates4 win4_9)
      (Packed.join
      (Fast6.window_sound rates4 win4_10)
      (Fast6.window_sound rates4 win4_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
