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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 64050 65628 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 65628 67206 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 67206 68784 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 68784 70362 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 70362 71940 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 71940 73518 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 73518 75096 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 75096 76674 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 76674 78252 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 78252 79830 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 79830 81408 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win3_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 81408 82987 23592834538918 38 2265000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 64050 82987 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
