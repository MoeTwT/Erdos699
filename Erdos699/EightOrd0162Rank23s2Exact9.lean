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

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 177671 179249 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 179249 180827 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 180827 182405 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 182405 183983 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 183983 185561 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 185561 187139 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 187139 188717 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 188717 190295 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 190295 191873 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 191873 193451 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 193451 195029 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win9_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 195029 196608 23592834538918 39 2265000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 177671 196608 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
