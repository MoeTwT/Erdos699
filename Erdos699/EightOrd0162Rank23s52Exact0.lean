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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 8148 9671 23569893552731 35 2255882 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 9671 11194 23569893552731 35 2255882 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 11194 12717 23569893552731 35 2255882 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 12717 14240 23569893552731 35 2255882 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 14240 15763 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 15763 17286 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 17286 18809 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 18809 20332 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 20332 21855 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 21855 23378 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 23378 24901 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem win0_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 24901 26425 23569893552731 36 2255882 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 8148 26425 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Packed.join
      (Fast6.window_sound rates4 win0_1)
      (Fast6.window_sound rates4 win0_2)))
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Packed.join
      (Fast6.window_sound rates4 win0_4)
      (Fast6.window_sound rates4 win0_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Fast6.window_sound rates4 win0_8)))
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Packed.join
      (Fast6.window_sound rates4 win0_10)
      (Fast6.window_sound rates4 win0_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
