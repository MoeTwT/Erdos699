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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 209204 210727 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 210727 212250 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 212250 213773 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 213773 215296 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 215296 216819 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 216819 218343 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 218343 219866 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 219866 221389 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 221389 222912 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 222912 224435 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 224435 225958 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win11_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 225958 227482 23569893552731 39 2255882 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 209204 227482 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Packed.join
      (Fast6.window_sound rates4 win11_1)
      (Fast6.window_sound rates4 win11_2)))
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Packed.join
      (Fast6.window_sound rates4 win11_4)
      (Fast6.window_sound rates4 win11_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_6)
      (Packed.join
      (Fast6.window_sound rates4 win11_7)
      (Fast6.window_sound rates4 win11_8)))
      (Packed.join
      (Fast6.window_sound rates4 win11_9)
      (Packed.join
      (Fast6.window_sound rates4 win11_10)
      (Fast6.window_sound rates4 win11_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
