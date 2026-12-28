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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 154370 155893 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 155893 157416 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 157416 158939 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 158939 160462 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 160462 161985 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 161985 163509 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 163509 165032 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 165032 166555 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 166555 168078 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 168078 169601 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 169601 171124 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win8_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 171124 172648 23569893552731 39 2255882 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 154370 172648 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Packed.join
      (Fast6.window_sound rates4 win8_1)
      (Fast6.window_sound rates4 win8_2)))
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Packed.join
      (Fast6.window_sound rates4 win8_4)
      (Fast6.window_sound rates4 win8_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_6)
      (Packed.join
      (Fast6.window_sound rates4 win8_7)
      (Fast6.window_sound rates4 win8_8)))
      (Packed.join
      (Fast6.window_sound rates4 win8_9)
      (Packed.join
      (Fast6.window_sound rates4 win8_10)
      (Fast6.window_sound rates4 win8_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
