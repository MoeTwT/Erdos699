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

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 117815 119338 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119338 120861 23569893552731 38 2255882 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 120861 122384 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 122384 123907 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 123907 125430 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 125430 126953 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 126953 128476 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 128476 129999 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 129999 131522 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131522 133045 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133045 134568 23569893552731 39 2255882 = true := by
  decide +kernel

private theorem win6_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 134568 136092 23569893552731 39 2255882 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 117815 136092 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Packed.join
      (Fast6.window_sound rates4 win6_1)
      (Fast6.window_sound rates4 win6_2)))
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Packed.join
      (Fast6.window_sound rates4 win6_4)
      (Fast6.window_sound rates4 win6_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_6)
      (Packed.join
      (Fast6.window_sound rates4 win6_7)
      (Fast6.window_sound rates4 win6_8)))
      (Packed.join
      (Fast6.window_sound rates4 win6_9)
      (Packed.join
      (Fast6.window_sound rates4 win6_10)
      (Fast6.window_sound rates4 win6_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
