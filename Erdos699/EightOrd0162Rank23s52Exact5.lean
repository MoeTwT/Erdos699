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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 99537 101060 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 101060 102583 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 102583 104106 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 104106 105629 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 105629 107152 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 107152 108676 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 108676 110199 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 110199 111722 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 111722 113245 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 113245 114768 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 114768 116291 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win5_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116291 117815 23569893552731 38 2255882 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 99537 117815 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Packed.join
      (Fast6.window_sound rates4 win5_1)
      (Fast6.window_sound rates4 win5_2)))
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Packed.join
      (Fast6.window_sound rates4 win5_4)
      (Fast6.window_sound rates4 win5_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_6)
      (Packed.join
      (Fast6.window_sound rates4 win5_7)
      (Fast6.window_sound rates4 win5_8)))
      (Packed.join
      (Fast6.window_sound rates4 win5_9)
      (Packed.join
      (Fast6.window_sound rates4 win5_10)
      (Fast6.window_sound rates4 win5_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
