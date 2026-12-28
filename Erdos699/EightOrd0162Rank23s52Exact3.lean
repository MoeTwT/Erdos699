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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 62981 64504 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 64504 66027 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 66027 67550 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 67550 69073 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 69073 70596 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 70596 72120 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 72120 73643 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 73643 75166 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 75166 76689 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 76689 78212 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 78212 79735 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win3_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 79735 81259 23569893552731 38 2255882 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 62981 81259 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Packed.join
      (Fast6.window_sound rates4 win3_1)
      (Fast6.window_sound rates4 win3_2)))
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Packed.join
      (Fast6.window_sound rates4 win3_4)
      (Fast6.window_sound rates4 win3_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_6)
      (Packed.join
      (Fast6.window_sound rates4 win3_7)
      (Fast6.window_sound rates4 win3_8)))
      (Packed.join
      (Fast6.window_sound rates4 win3_9)
      (Packed.join
      (Fast6.window_sound rates4 win3_10)
      (Fast6.window_sound rates4 win3_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
