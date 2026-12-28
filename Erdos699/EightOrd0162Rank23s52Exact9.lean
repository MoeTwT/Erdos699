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

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 172648 174171 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 174171 175694 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 175694 177217 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 177217 178740 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 178740 180263 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 180263 181787 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 181787 183310 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 183310 184833 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 184833 186356 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 186356 187879 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 187879 189402 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win9_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 189402 190926 23569893552731 39 2255882 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 172648 190926 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Packed.join
      (Fast6.window_sound rates4 win9_1)
      (Fast6.window_sound rates4 win9_2)))
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Packed.join
      (Fast6.window_sound rates4 win9_4)
      (Fast6.window_sound rates4 win9_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_6)
      (Packed.join
      (Fast6.window_sound rates4 win9_7)
      (Fast6.window_sound rates4 win9_8)))
      (Packed.join
      (Fast6.window_sound rates4 win9_9)
      (Packed.join
      (Fast6.window_sound rates4 win9_10)
      (Fast6.window_sound rates4 win9_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
