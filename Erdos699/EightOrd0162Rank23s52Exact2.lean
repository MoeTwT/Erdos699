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

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 44703 46226 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 46226 47749 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 47749 49272 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 49272 50795 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 50795 52318 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 52318 53842 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 53842 55365 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 55365 56888 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 56888 58411 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 58411 59934 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 59934 61457 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win2_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 61457 62981 23569893552731 38 2255882 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 44703 62981 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Packed.join
      (Fast6.window_sound rates4 win2_1)
      (Fast6.window_sound rates4 win2_2)))
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Packed.join
      (Fast6.window_sound rates4 win2_4)
      (Fast6.window_sound rates4 win2_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_6)
      (Packed.join
      (Fast6.window_sound rates4 win2_7)
      (Fast6.window_sound rates4 win2_8)))
      (Packed.join
      (Fast6.window_sound rates4 win2_9)
      (Packed.join
      (Fast6.window_sound rates4 win2_10)
      (Fast6.window_sound rates4 win2_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
