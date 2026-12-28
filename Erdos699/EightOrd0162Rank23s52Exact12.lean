module

public import Erdos699.EightOrd0162Rank23s52Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 227482 229005 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 229005 230528 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 230528 232051 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 232051 233574 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 233574 235097 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 235097 236621 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 236621 238144 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 238144 239667 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 239667 241190 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 241190 242713 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win12_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242713 244236 23569893552731 40 2255882 = true := by
  decide +kernel

private theorem win12_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 244236 245760 23569893552731 40 2255882 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 227482 245760 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
