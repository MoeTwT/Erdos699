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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 234792 236340 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 236340 237888 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 237888 239436 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239436 240984 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 240984 242532 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242532 244080 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 244080 245628 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 245628 247176 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 247176 248724 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 248724 250272 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 250272 251820 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win12_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 251820 253369 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 234792 253369 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Packed.join
      (Fast6.window_sound rates4 win12_1)
      (Fast6.window_sound rates4 win12_2)))
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Packed.join
      (Fast6.window_sound rates4 win12_4)
      (Fast6.window_sound rates4 win12_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_6)
      (Packed.join
      (Fast6.window_sound rates4 win12_7)
      (Fast6.window_sound rates4 win12_8)))
      (Packed.join
      (Fast6.window_sound rates4 win12_9)
      (Packed.join
      (Fast6.window_sound rates4 win12_10)
      (Fast6.window_sound rates4 win12_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
