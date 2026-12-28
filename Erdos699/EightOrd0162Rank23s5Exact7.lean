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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 141904 143452 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 143452 145000 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 145000 146548 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 146548 148096 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 148096 149644 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 149644 151192 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win7_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 151192 152740 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win7_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 152740 154288 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win7_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 154288 155836 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win7_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 155836 157384 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win7_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 157384 158932 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win7_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 158932 160481 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 141904 160481 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Packed.join
      (Fast6.window_sound rates4 win7_1)
      (Fast6.window_sound rates4 win7_2)))
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Packed.join
      (Fast6.window_sound rates4 win7_4)
      (Fast6.window_sound rates4 win7_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_6)
      (Packed.join
      (Fast6.window_sound rates4 win7_7)
      (Fast6.window_sound rates4 win7_8)))
      (Packed.join
      (Fast6.window_sound rates4 win7_9)
      (Packed.join
      (Fast6.window_sound rates4 win7_10)
      (Fast6.window_sound rates4 win7_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
