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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 190926 192449 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 192449 193972 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 193972 195495 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 195495 197018 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 197018 198541 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 198541 200065 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 200065 201588 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 201588 203111 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 203111 204634 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 204634 206157 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 206157 207680 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win10_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 207680 209204 23569893552731 39 2255882 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 190926 209204 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Packed.join
      (Fast6.window_sound rates4 win10_1)
      (Fast6.window_sound rates4 win10_2)))
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Packed.join
      (Fast6.window_sound rates4 win10_4)
      (Fast6.window_sound rates4 win10_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_6)
      (Packed.join
      (Fast6.window_sound rates4 win10_7)
      (Fast6.window_sound rates4 win10_8)))
      (Packed.join
      (Fast6.window_sound rates4 win10_9)
      (Packed.join
      (Fast6.window_sound rates4 win10_10)
      (Fast6.window_sound rates4 win10_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
