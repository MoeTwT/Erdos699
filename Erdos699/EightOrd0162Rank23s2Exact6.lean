module

public import Erdos699.EightOrd0162Rank23s2Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 120860 122438 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 122438 124016 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 124016 125594 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 125594 127172 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127172 128750 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 128750 130328 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 130328 131906 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131906 133484 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133484 135062 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135062 136640 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 136640 138218 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win6_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 138218 139797 23592834538918 39 2265000 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 120860 139797 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
